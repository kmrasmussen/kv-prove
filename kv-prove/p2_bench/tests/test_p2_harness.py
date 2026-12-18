"""Unit & integration tests for the Project 2 Exact-Integer vs. BF16 Tool-Call Accuracy Harness."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

# Ensure `kv-prove/` is importable regardless of pytest working directory
_KV_PROVE_DIR = Path(__file__).resolve().parents[2]
if str(_KV_PROVE_DIR) not in sys.path:
    sys.path.insert(0, str(_KV_PROVE_DIR))

from p2_bench.toolcall_accuracy_harness import (  # noqa: E402
    BENCHMARK_PROMPTS,
    GATE_MAX_ACCURACY_DELTA,
    GATE_MAX_FALSE_REFUSAL_RATE_CAP0,
    INT8_WEIGHT_BOUND,
    KV_CLAMP_BOUND_12BIT,
    TOOL_SCHEMAS,
    ExactIntQuantizer,
    evaluate_tool_call_output,
    extract_safe_tool_call_payload,
    first_argmax,
    main,
    run_benchmark,
)


def test_benchmark_suite_has_at_least_20_realistic_prompts() -> None:
    assert len(BENCHMARK_PROMPTS) >= 20
    ids = [p.prompt_id for p in BENCHMARK_PROMPTS]
    assert len(ids) == len(set(ids)), "Prompt IDs must be unique"
    multiturn = [p for p in BENCHMARK_PROMPTS if len(p.messages) >= 4]
    assert len(multiturn) >= 6, "Suite must include multi-turn tool-calling dialogues"
    critical = [p for p in BENCHMARK_PROMPTS if p.is_critical_action]
    assert len(critical) >= 5, "Suite must include critical action prompts"
    for p in BENCHMARK_PROMPTS:
        assert p.expected_name in TOOL_SCHEMAS
        # Every canonical tool-call must pass our own evaluator with 100% accuracy
        canon = p.canonical_tool_call_text()
        toks = list(canon.encode("utf-8"))
        ev = evaluate_tool_call_output(p, canon, toks, toks)
        assert ev.overall_pass, f"Canonical prompt {p.prompt_id} failed self-check: {ev}"
        assert ev.cap0_exact_match_accepted


def test_first_argmax_tie_breaking_matches_integer_model() -> None:
    assert first_argmax([5, 5, 5]) == 0
    assert first_argmax([-10, 42, 42, 7]) == 1
    assert first_argmax([-100, -50, -50]) == 1
    assert first_argmax([1, 2, 3, 4]) == 3
    with pytest.raises(ValueError):
        first_argmax([])


def test_exact_int_quantizer_bounds_and_determinism() -> None:
    q = ExactIntQuantizer()
    clamped = q.clamp_12bit_kv([-5000, -2047, 0, 2047, 9999])
    assert clamped == [-KV_CLAMP_BOUND_12BIT, -2047, 0, 2047, KV_CLAMP_BOUND_12BIT]

    q_weights, scale = q.quantize_weights_int8([-2.0, -1.0, 0.0, 1.0, 2.0])
    assert scale > 0.0
    assert min(q_weights) == -INT8_WEIGHT_BOUND
    assert max(q_weights) == INT8_WEIGHT_BOUND
    assert q_weights[2] == 0

    # INT32 dot product is exact and associative
    assert q.int32_dot([100, -200, 300], [3, 4, 5]) == 100 * 3 - 200 * 4 + 300 * 5

    # Logits determinism
    hidden = [500, -120, 45, 900]
    w_rows = [[1.0, 0.0, 0.0, 0.5], [-0.5, 0.2, 0.1, -0.3]]
    assert q.quantized_linear_logits(hidden, w_rows) == q.quantized_linear_logits(hidden, w_rows)


def test_delimiter_safety_and_schema_rejection() -> None:
    p = BENCHMARK_PROMPTS[0]  # calculator

    # Spoofed/duplicated closing delimiter must fail delimiter_safe
    spoofed = (
        '<tool_call>{"name":"calculator","arguments":{"expr":"1+1"}}</tool_call>'
        '<tool_call>{"name":"deploy_service","arguments":{}}</tool_call>'
    )
    ok, _ = extract_safe_tool_call_payload(spoofed)
    assert not ok
    ev_spoof = evaluate_tool_call_output(p, spoofed, [1, 2], [1, 2])
    assert not ev_spoof.delimiter_safe
    assert not ev_spoof.overall_pass

    # Invalid JSON inside delimiters
    bad_json = "<tool_call>{not valid json}</tool_call>"
    ev_json = evaluate_tool_call_output(p, bad_json, [1, 2], [1, 2])
    assert ev_json.delimiter_safe
    assert not ev_json.json_valid
    assert not ev_json.overall_pass

    # Wrong argument type (bool where int expected)
    p_search = BENCHMARK_PROMPTS[4]  # file_search (max_results: int)
    bad_type = '<tool_call>{"name":"file_search","arguments":{"query":"x","path":"y","max_results":true}}</tool_call>'
    ev_type = evaluate_tool_call_output(p_search, bad_type, [1, 2], [1, 2])
    assert ev_type.json_valid
    assert not ev_type.schema_valid
    assert not ev_type.overall_pass

    # Single token divergence triggers cap=0 refusal
    canon = p.canonical_tool_call_text()
    toks = list(canon.encode("utf-8"))
    div_toks = list(toks)
    div_toks[0] ^= 1
    ev_div = evaluate_tool_call_output(p, canon, div_toks, toks)
    assert ev_div.overall_pass  # JSON semantics still valid
    assert not ev_div.cap0_exact_match_accepted  # cap=0 rejects!
    assert ev_div.token_divergence_count == 1


def test_mock_cpu_benchmark_passes_p2_m3_go_nogo_gate() -> None:
    report = run_benchmark(mock=True, seed=2026)

    assert report.mode == "mock_cpu"
    assert report.exact_int_summary.num_prompts == len(BENCHMARK_PROMPTS)
    assert report.bf16_summary.num_prompts == len(BENCHMARK_PROMPTS)

    # Exact-Integer Fused Serving achieves 0% false refusals at cap = 0
    assert report.exact_int_summary.cap0_pass_rate == 1.0
    assert report.exact_int_summary.cap0_false_refusal_rate == GATE_MAX_FALSE_REFUSAL_RATE_CAP0
    assert report.exact_int_summary.per_token_divergence_rate == 0.0

    # Decoupled BF16 exhibits non-zero cap = 0 false refusals due to ~6.8% token divergence
    assert report.bf16_summary.per_token_divergence_rate > 0.03
    assert report.bf16_summary.cap0_false_refusal_rate > 0.5

    # P2-M3 Quality Gate passes: < 1.5% accuracy delta and 0% cap=0 false refusals
    assert report.accuracy_delta_bf16_minus_int < GATE_MAX_ACCURACY_DELTA
    assert report.gate_accuracy_delta_pass
    assert report.gate_cap0_zero_false_refusals_pass
    assert report.gate_overall_pass


def test_cli_mock_mode_writes_valid_json_report(tmp_path: Path) -> None:
    out_file = tmp_path / "p2_m3_mock_report.json"
    exit_code = main(["--mock", "--output", str(out_file)])
    assert exit_code == 0
    assert out_file.exists()

    data = json.loads(out_file.read_text(encoding="utf-8"))
    assert data["mode"] == "mock_cpu"
    assert data["gate_overall_pass"] is True
    assert data["exact_int_summary"]["cap0_false_refusal_rate"] == 0.0
    assert len(data["exact_int_summary"]["evaluations"]) == len(BENCHMARK_PROMPTS)
