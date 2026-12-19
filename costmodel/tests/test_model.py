"""Numerical cross-check: model.py satisfies the identities proved in lean/KVCost/Session.lean.
(Checks the Python mirror of the MODEL; says nothing about the real system.)"""
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from model import (inc_m_session, lg, merge_rows_at, merge_rows_levelwise, pop, Units, attn_turn, inc_session, inc_turn, kv_turn, post_hoc, pre, reprove_session,
                   reprove_turn, tri, crossover_turn, crossover_session)


def rand_case(rng):
    N = rng.randint(1, 30)
    c = [rng.randint(0, 50) for _ in range(N)]
    u = Units(*(rng.randint(0, 9) for _ in range(6)))
    return u, c, N


def test_identities():
    rng = random.Random(0)
    for _ in range(500):
        u, c, N = rand_case(rng)
        assert sum(attn_turn(c, t) for t in range(N)) == tri(pre(c, N))                       # attn_telescope
        kv = sum(kv_turn(u, c, t) for t in range(N))
        assert inc_session(u, c) + u.F == post_hoc(u, c) + N * u.F + kv                     # inc_eq_postHoc_add_tax
        for t in range(N):                                                                     # reprove_turn_decomp
            assert inc_turn(u, c, t) + u.a * pre(c, t) + u.b * tri(pre(c, t)) == reprove_turn(u, c, t) + kv_turn(u, c, t)


def test_const_ratios_and_crossover():
    rng = random.Random(1)
    for _ in range(300):
        N, k = rng.randint(1, 40), rng.randint(1, 40)
        R = sum(tri((t + 1) * k) for t in range(N))
        I = tri(N * k)
        assert 2 * sum((t + 1) * k for t in range(N)) == (N + 1) * N * k                      # trace_ratio_const
        assert 12 * N * R == 2 * (N + 1) * (2 * N + 1) * I + N * k * (N + 1) * (N - 1)          # attn_ratio_const_exact
        assert (N + 1) * (2 * N + 1) * I <= 6 * N * R                                         # attn_ratio_lower
        assert 2 * k * 6 * N * R <= (2 * k + 1) * (N + 1) * (2 * N + 1) * I                   # attn_ratio_upper
        u = Units(*(rng.randint(0, 9) for _ in range(6)))
        c = [k] * N
        t0 = crossover_turn(u, k)
        if t0 is not None:
            for t in range(t0, N):
                assert inc_turn(u, c, t) < reprove_turn(u, c, t)                               # const_turn_crossover
        n0 = crossover_session(u, k)
        if n0 is not None and n0 <= N:
            assert inc_session(u, c[:n0]) < reprove_session(u, c[:n0])                         # const_session_crossover


def test_merged():
    rng = random.Random(2)
    for _ in range(500):
        u, c, N = rand_case(rng)
        u = u.but(h=rng.randint(0, 9))
        mr = sum(merge_rows_at(c, t) for t in range(N))
        assert mr == merge_rows_levelwise(c, N)                                                # per-turn == Lean mergeRows
        assert mr <= lg(N) * pre(c, N) <= pre(c, N) * (lg(N) + 1)                               # mergeRows_le(_lg)
        assert sum(pop(t) for t in range(N)) <= N * (lg(N) + 1)                                # stackReads_le
        kvm = u.e * pre(c, N) + u.f * sum(pre(c, t) for t in range(N)) + u.g * sum(pop(t) for t in range(N))
        assert inc_m_session(u, c) + u.F == post_hoc(u, c) + N * u.F + kvm + u.h * mr          # incM_eq_postHoc_add_tax


def test_paper_formula_off_by_two():
    # N=1: re-proving and incremental prove the same pairs; the draft's ratio (N+1)(2N+1)/(3N) says 2.
    assert sum(tri((t + 1) * 7) for t in range(1)) == tri(7)


if __name__ == "__main__":
    test_identities(); test_const_ratios_and_crossover(); test_merged(); test_paper_formula_off_by_two(); print("ok")
