-- SPDX-License-Identifier: Apache-2.0
/-
KVSound/MultiTurnZKSim.lean:
The salted-leaf ZK step of `KVSound/MultiTurnZK.lean`, restated with a RESTRICTED simulator.

Why: in `multiTurn_rom_zk` the simulator `Sim` is an arbitrary value chosen after the execution
`R`, so it may be built from `R`'s secrets (e.g. `simTurn := R.turnView` up to tapes), which makes
`hTurnHVZK` hold with `ε = 0`. The theorem then says nothing about hiding.

Here the secret is an explicit index. A `KVScheme` is a family `exec : Secret → RealKVSession`
over one layout. The simulator is a single `KVSessionSim`, quantified BEFORE the secret, and the
simulated experiment `simSessionExp Sim leak V` reads only `Sim`, the public leak and `V`. So the
simulator cannot depend on the secret: it must work for every secret with the given leak. This
is the usual quantifier order of zero-knowledge (`∃ Sim, ∀ witness`).

What is proved (no `sorry`, no `admit`, no custom axioms):
1. `KVScheme.multiTurn_rom_zk_restricted`: if ONE per-turn simulator, which receives only the turn
   index, the turn's leak and a fresh tape, is `ε t`-close to every secret's per-turn view
   (`KVScheme.TurnHVZK`), then the same `Sim` is close to every secret's whole session, with error
   `(∑ t, ε t) + (q + |ι|) * |ι| / 2^256`, and its query log is consistent with probability 1.
   Stated as `∃ Sim, ∀ secret, …` in `KVScheme.exists_restricted_sim`.
2. `KVScheme.multiTurn_rom_indistinguishable_restricted`: under the same hypothesis, two secrets
   with the same leak give sessions within `2 * (…)`.
3. Non-vacuity (`Toy`): a concrete one-turn scheme whose secret is an arbitrary byte string held
   in the model stack `C_W`, and whose turn opens one KV leaf with public content. Its restricted
   per-turn HVZK holds with `ε = 0` (`Toy.turnHVZK`), so any two secrets with the same public
   content are within `2 * (q + 2) * (2 / 2^256)` against every passive `q`-query verifier
   (`Toy.hides_model`). This is a hiding statement in which the secret genuinely varies.

What is still assumed or idealised (unchanged from `MultiTurnZK.lean`):
- For real KV-Prove turns the per-turn hypothesis `TurnHVZK` is not discharged; only the toy
  scheme discharges it, and the toy opens no secret-dependent payload.
- The same idealised model: every leaf digest published, no Merkle tree, seal, Fiat-Shamir or PoW;
  passive verifier; payloads are fixed functions of the secret (no masking randomness); the `R4`
  copy discipline of `SessionStackLayout` is a hypothesis that KV-Prove's prover does not
  implement; `C_W` fresh per session.
-/
import KVSound.MultiTurnZK

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace KVSound
open VerifiableInference FlashProve.Compiler HashCore.ZK Prob

section Restricted
variable {T : ℕ} {L : SessionStackLayout T} {PublicLeak ProofMsg : Type}

/-- A family of executions of the idealised model over one layout, indexed by the secret
(model weights and KV cache, in whatever form the scheme chooses). -/
structure KVScheme (L : SessionStackLayout T) (PublicLeak ProofMsg : Type) where
  Secret : Type
  exec : Secret → RealKVSession L PublicLeak ProofMsg

/-- Restricted per-turn HVZK: ONE simulator `Sim`, fixed before the secret, whose per-turn output
reads only the turn, the turn's leak and a fresh tape, is `ε t`-close to the per-turn view of
EVERY secret. -/
def KVScheme.TurnHVZK (Sch : KVScheme L PublicLeak ProofMsg)
    (Sim : KVSessionSim L PublicLeak ProofMsg) (ε : Fin T → ℝ≥0∞) : Prop :=
  ∀ (s : Sch.Secret) (t : Fin T),
    statisticalDistance
      (eventProbability ((unif ((Sch.exec s).RealTape t)).map ((Sch.exec s).turnView t)))
      (eventProbability ((unif (Sim.SimTape t)).map (Sim.simTurn t ((Sch.exec s).leak t))))
      ≤ ε t

/-- Session-level ZK with a restricted simulator: for every secret and every passive `q`-query
verifier, the real experiment is close to `simSessionExp Sim leak V`, which reads only `Sim`, the
public leak and `V`. -/
def KVScheme.SessionZK (Sch : KVScheme L PublicLeak ProofMsg)
    (Sim : KVSessionSim L PublicLeak ProofMsg) (ε : Fin T → ℝ≥0∞) : Prop :=
  ∀ (s : Sch.Secret) (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) (q : ℕ),
    V.QueryBound q →
    statisticalDistance
      (VerifiableInference.Prob (realSessionROA (Sch.exec s) V))
      (eventProbability (simSessionExp Sim (Sch.exec s).leak V))
      ≤ (∑ t : Fin T, ε t) +
        ((q + L.totalLeaves : ℕ) : ℝ≥0∞) * ((L.totalLeaves : ℝ≥0∞) / 2 ^ 256) ∧
    eventProbability (simSessionExp Sim (Sch.exec s).leak V) {v | ¬ v.queryLog.Consistent} = 0

/-- `multiTurn_rom_zk` with a restricted simulator: per-turn HVZK for one secret-independent
simulator lifts to the whole session, for every secret, with the same simulator. -/
theorem KVScheme.multiTurn_rom_zk_restricted (Sch : KVScheme L PublicLeak ProofMsg)
    (Sim : KVSessionSim L PublicLeak ProofMsg) (ε : Fin T → ℝ≥0∞)
    (h : Sch.TurnHVZK Sim ε) : Sch.SessionZK Sim ε :=
  fun s V _ hq => multiTurn_rom_zk (Sch.exec s) Sim ε (h s) V hq

/-- The `∃ Sim, ∀ secret` form. -/
theorem KVScheme.exists_restricted_sim (Sch : KVScheme L PublicLeak ProofMsg)
    (ε : Fin T → ℝ≥0∞) (h : ∃ Sim, Sch.TurnHVZK Sim ε) :
    ∃ Sim : KVSessionSim L PublicLeak ProofMsg, Sch.SessionZK Sim ε :=
  let ⟨Sim, hSim⟩ := h
  ⟨Sim, Sch.multiTurn_rom_zk_restricted Sim ε hSim⟩

/-- Indistinguishability of two secrets with the same leak, under restricted per-turn HVZK. -/
theorem KVScheme.multiTurn_rom_indistinguishable_restricted (Sch : KVScheme L PublicLeak ProofMsg)
    (Sim : KVSessionSim L PublicLeak ProofMsg) (ε : Fin T → ℝ≥0∞)
    (h : Sch.TurnHVZK Sim ε) (s₁ s₂ : Sch.Secret)
    (hSameLeak : (Sch.exec s₁).leak = (Sch.exec s₂).leak)
    (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) {q : ℕ} (hq : V.QueryBound q) :
    statisticalDistance
      (VerifiableInference.Prob (realSessionROA (Sch.exec s₁) V))
      (VerifiableInference.Prob (realSessionROA (Sch.exec s₂) V))
      ≤ 2 * ((∑ t : Fin T, ε t) +
          ((q + L.totalLeaves : ℕ) : ℝ≥0∞) * ((L.totalLeaves : ℝ≥0∞) / 2 ^ 256)) :=
  multiTurn_rom_indistinguishable (Sch.exec s₁) (Sch.exec s₂) hSameLeak Sim ε (h s₁) (h s₂) V hq

end Restricted

theorem statisticalDistance_self {α : Type} (p : Set α → ℝ≥0∞) : statisticalDistance p p = 0 := by
  refine le_antisymm (iSup_le fun _ => by simp) (by simp)

/-! ## Non-vacuity: a one-turn toy scheme -/

namespace Toy

/-- One turn; `C_W` and `C_kv[0]` each have one copy of one leaf. -/
def layout : SessionStackLayout 1 where
  modelCopies := 1
  modelLeaves := 1
  modelTree := 0
  modelPadded := false
  kvCopies := fun _ => 1
  kvLeaves := fun _ => 1
  kvTree := fun _ => 1
  kvPadded := fun _ => false
  budgetModel := le_refl 1
  budgetKV := fun _ => by omega

theorem totalLeaves_layout : layout.totalLeaves = 2 := by
  simp [SessionStackLayout.totalLeaves, layout]

/-- The one reference turn `0` opens: leaf `0` of `C_kv[0]`. -/
def kvRef : ActiveRef layout 0 := .kv 0 (le_refl _) ⟨0, Nat.one_pos⟩

/-- Secret `(w, c)`: `w` is the hidden model leaf, `c` the KV leaf, which is also the leak. -/
def scheme : KVScheme layout Bytes Unit where
  Secret := Bytes × Bytes
  exec s :=
    { modelPayload := fun _ _ => s.1
      kvPayload := fun _ _ _ => s.2
      leak := fun _ => s.2
      RealTape := fun _ => Unit
      realTurn := fun _ _ => ([.kv 0 (Nat.zero_le _) ⟨0, Nat.one_pos⟩], ())
      realTurnNodup := fun _ _ => List.nodup_singleton _ }

/-- The simulator: it receives the leak `c` and opens the KV leaf with content `c`. It has no
access to `w`. -/
def sim : KVSessionSim layout Bytes Unit where
  SimTape := fun _ => Unit
  simTurn := fun _ c _ => ([(.kv 0 (Nat.zero_le _) ⟨0, Nat.one_pos⟩, c)], ())

theorem turnHVZK : scheme.TurnHVZK sim (fun _ => 0) := by
  intro s t
  have hview : (scheme.exec s).turnView t = sim.simTurn t ((scheme.exec s).leak t) := by
    funext tape
    rfl
  rw [hview]
  exact (statisticalDistance_self _).le

/-- Hiding of the model leaf: two secrets with the same public KV content are within
`2 * ((q + 2) * (2 / 2^256))` against every passive `q`-query verifier. -/
theorem hides_model (w₁ w₂ c : Bytes)
    (V : AdaptiveSessionVerifier layout Bytes Unit) {q : ℕ} (hq : V.QueryBound q) :
    statisticalDistance
      (VerifiableInference.Prob (realSessionROA (scheme.exec (w₁, c)) V))
      (VerifiableInference.Prob (realSessionROA (scheme.exec (w₂, c)) V))
      ≤ 2 * (((q + 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) / 2 ^ 256)) := by
  have h := scheme.multiTurn_rom_indistinguishable_restricted sim (fun _ => 0) turnHVZK
    (w₁, c) (w₂, c) rfl V hq
  simpa [totalLeaves_layout] using h

end Toy

end KVSound
