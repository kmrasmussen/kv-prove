"""Cost MODEL of one KV-Prove session on FlashProve 2 (lane CM).

This module mirrors `costmodel/lean/KVCost/Session.lean` definition for definition
(turns 0-indexed, `pre(c, t)` = prefix before turn t). Everything here is MODEL: unit
costs in, work units out. It says nothing about the real system until the unit costs
are calibrated (calibrate.py, toy MEASUREMENTS) or assumed (project.py, PROJECTION).
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Sequence


def tri(n: float) -> float:
    """Causal query-key pairs among n tokens, diagonal included: n(n+1)/2."""
    return n * (n + 1) / 2


def pre(c: Sequence[float], t: int) -> float:
    """P_t: tokens before turn t (0-indexed)."""
    return float(sum(c[:t]))


@dataclass(frozen=True)
class Units:
    """Unit costs (any consistent unit, e.g. H100-seconds).

    F per batch; a per token of token-local trace; b per causal query-key pair;
    e per exported token (2*L*d_kv entries); f per prefix token read per turn;
    g per KV stack opened per turn (prover side);
    h per KV row re-committed by a merge (merged design only).
    """
    F: float = 0.0
    a: float = 0.0
    b: float = 0.0
    e: float = 0.0
    f: float = 0.0
    g: float = 0.0
    h: float = 0.0  # per KV row re-committed by a Bentley-Saxe merge (merged design)

    def but(self, **kw) -> "Units":
        return replace(self, **kw)


def attn_turn(c, t):
    return c[t] * pre(c, t) + tri(c[t])


def kv_turn(u: Units, c, t):
    return u.e * c[t] + u.f * pre(c, t) + u.g * t


def kv_parts(u: Units, c, t):
    return {"export": u.e * c[t], "read": u.f * pre(c, t), "stacks": u.g * t}


def inc_turn(u: Units, c, t):
    return u.F + u.a * c[t] + u.b * attn_turn(c, t) + kv_turn(u, c, t)


def reprove_turn(u: Units, c, t):
    P1 = pre(c, t + 1)
    return u.F + u.a * P1 + u.b * tri(P1)


def inc_session(u, c):
    return sum(inc_turn(u, c, t) for t in range(len(c)))


def reprove_session(u, c):
    return sum(reprove_turn(u, c, t) for t in range(len(c)))


def post_hoc(u, c):
    P = pre(c, len(c))
    return u.F + u.a * P + u.b * tri(P)


def ver_turn(V0, v, t):
    """Verifier work of turn t: base V0 + v per earlier KV stack opened."""
    return V0 + v * t


def crossover_turn(u: Units, c: float):
    """Lean `const_turn_crossover`: with D = (a-f)c - g > 0, every turn t with
    e*c < t*D is strictly cheaper incremental than re-proving. Returns the first such t
    (0-indexed), or None if D <= 0 (then the sufficient condition never fires)."""
    D = (u.a - u.f) * c - u.g
    if D <= 0:
        return None
    t = int(u.e * c // D) + 1
    return t


def crossover_session(u: Units, c: float):
    """Lean `const_session_crossover`: N+1 turns with 2*e*c < N*D suffice. Returns the
    least number of turns N+1 that the sufficient condition certifies."""
    D = (u.a - u.f) * c - u.g
    if D <= 0:
        return None
    N = int(2 * u.e * c // D) + 1
    return N + 1


# ---------------------------------------------------------------- merged design (Merged.lean)

def pop(n: int) -> int:
    """Blocks held after n turns under Bentley-Saxe merging (1-bits of n)."""
    return bin(n).count("1")


def lg(n: int) -> int:
    return n.bit_length() - 1 if n >= 2 else 0


def ctz(n: int) -> int:
    return (n & -n).bit_length() - 1


def merges_at(t: int) -> int:
    """Merge proofs made at the end of turn t (0-indexed): the carry chain of t -> t+1."""
    return ctz(t + 1)


def merge_rows_at(c, t):
    """Rows re-committed by the merges at the end of turn t: one per level j = 1..ctz(t+1),
    over the window of the last 2^j turns."""
    m = t + 1
    return sum(pre(c, m) - pre(c, m - 2 ** j) for j in range(1, ctz(m) + 1))


def merge_rows_levelwise(c, N):
    """Lean `mergeRows`: sum over levels 1..lg N of complete aligned windows."""
    return sum(pre(c, (N // 2 ** j) * 2 ** j) for j in range(1, lg(N) + 1))


def kv_m_parts(u: Units, c, t):
    return {"export": u.e * c[t], "read": u.f * pre(c, t), "stacks": u.g * pop(t),
            "merge": u.h * merge_rows_at(c, t)}


def inc_m_turn(u: Units, c, t):
    """Per-turn cost of a merged incremental turn (its merges charged to it)."""
    return u.F + u.a * c[t] + u.b * attn_turn(c, t) + sum(kv_m_parts(u, c, t).values())


def inc_m_session(u, c):
    return sum(inc_m_turn(u, c, t) for t in range(len(c)))


def ver_m_turn(V0, v, t):
    """Verifier of a merged turn: base + v per block opened + v per merge proof checked."""
    return V0 + v * (pop(t) + merges_at(t))
