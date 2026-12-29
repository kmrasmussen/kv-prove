/-
KVSound/SafeguardBound.lean: the safeguard verdict bound to the proof.

`KVSound/SafeguardSession.lean` (`multiTurn_soundSG`) takes the verdicts as a fixed session parameter
`verdict : Fin T → ℕ` and asks every accepted batch to enforce `sg guard … (verdict t)`. A batch cannot do that for a
safeguard that flags some requests and not others: the verdict is not something the batch computes. This file binds
the verdict to the proof as FlashProve 2 does (`Face/Iop.lean`, `Protocol.verdict : Outcome → ℕ → Bytes → Option Verdict`,
`Protocol.verdictGoal`): each turn has a verdict reader `rd t outcome slot masks`, read off the batch's outcome and the
slot's sealed masks. The session proof names its verdicts (`SessionProofV.verdicts`), and turn `t`'s client check
additionally tests `rd t outcome slot masks = some (verdicts t)` (`turnProtoV`, a `holds` that is the turn's `holds`
and that test). The per-turn hypothesis `BatchSoundV` is FlashProve 2's verdict-goal shape: at every slot, every
verdict the reader gives is right (`TurnStepClaimSG` at that verdict); it no longer names a verdict fixed in advance.

`multiTurn_soundV`: the ROM bound of `multiTurn_sound`, with the event over the verdicts the accepted proof names.

Generic part: `BatchSoundGoal`, `turnRBRG`, `turnRegularG`, `sessionFamilyG` are PR #50's per-turn soundness and
session family for any per-turn goal (they specialise to `…SG` and to the plain claim).

Scope (honest): the safeguard secret `guard` is still a public parameter, not a committed and extracted stack. See the
evidence file of this track for what remains.
-/
import KVSound.SafeguardSession

noncomputable section
open scoped Classical ENNReal

namespace KVSound
open VerifiableInference FlashProve.Compiler HashCore.Game
open HashCore hiding Bytes
open KL.Eval.Transformer
open MeasureTheory

namespace KVSession
variable {T : ℕ} {G : Type} (S : KVSession T)

/-! ## 1. Per-turn soundness for an arbitrary goal -/

/-- Each turn's batch enforces `goal t` at every slot, for the secrets the copies fix (PR #50's `batchSound` shape). -/
def BatchSoundGoal (goal : (t : Fin T) → (S.turnProto t).Goal) : Prop :=
  ∀ (t : Fin T) (string : List Bytes), S.GoodString string → ∀ (options : Bytes)
    (datas : Fin (t.val + 2) → Bytes × Bytes) (copies : Fin (t.val + 2) → Oracle) (slots : ℕ → Sealed),
    S.modelPart.copy.2.Holds (copies 0) →
    (∀ j : Fin (t.val + 1), (S.kvPart ⟨j.val, by omega⟩).copy.2.Holds (copies j.succ)) →
    ((S.batch t).rounds string options datas).Enforces
      (fun outcome => ∀ secrets : (∀ i : Fin (t.val + 2), TurnSecret t.val i),
        S.FixesW string (datas 0) (copies 0) (turnModel secrets) →
        (∀ j : Fin (t.val + 1),
          S.FixesKV ⟨j.val, by omega⟩ string (datas j.succ) (copies j.succ) (secrets j.succ)) →
        ∀ slot < (S.batch t).slots, goal t secrets outcome slot (slots slot))
      (List.ofFn fun i : Fin (t.val + 2) =>
        (((S.turnProto t).stack i).copy.1, copies i))
      (S.batchErrors t options)

variable (goal : (t : Fin T) → (S.turnProto t).Goal)

def turnRBRG (hB : S.BatchSoundGoal goal) (t : Fin T) :
    (S.turnProto t).RoundByRound (S.turnExt t)
      (goal t) (S.turnErr t) where
  Good := S.GoodString
  Fixes := fun i =>
    if h : i.val = 0 then by
      have ht : TurnSecret t.val i = KL.Eval.Network scheme := by simp [TurnSecret, h]
      exact ht ▸ S.FixesW
    else by
      have ht : TurnSecret t.val i = List KV := by simp [TurnSecret, h]
      exact ht ▸ S.FixesKV ⟨i.val - 1, by omega⟩
  Separates := fun i =>
    if i.val = 0 then S.SeparatesW else S.SeparatesKV ⟨i.val - 1, by omega⟩
  sampleError := fun i =>
    if i.val = 0 then S.modelSampleError else S.kvSampleError ⟨i.val - 1, by omega⟩
  sample := fun i => Fin.cases S.modelSample (fun j => S.kvSample ⟨j.val, by omega⟩) i
  stackErrors := fun i =>
    if i.val = 0 then S.modelErrors else S.kvErrors ⟨i.val - 1, by omega⟩
  batchErrors := S.batchErrors t
  string := S.stringChance
  total := fun os ob => by
    rw [Fin.sum_univ_succ]
    exact S.turnTotalBound t os ob
  ties := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · intro string hg anchor point ha hp hsep
      exact S.modelTies string hg anchor point ha hp hsep
    · intro string hg anchor point ha hp hsep
      exact S.kvTies ⟨j.val, by omega⟩ string hg anchor point ha hp hsep
  batch := fun string hg options datas copies slots hcopies => by
    have hbase := hB t string hg options datas copies slots (hcopies 0) (fun j => hcopies j.succ)
    exact rounds_enforces_mono
      (fun outcome hout secrets hfix slot hslot => hout secrets (hfix 0) (fun j => hfix j.succ) slot hslot)
      _ hbase


theorem turnRegularG (hB : S.BatchSoundGoal goal) (t : Fin T) :
    (S.turnRBRG goal hB t).Regular where
  stackReg := fun i => Fin.cases S.modelReg (fun j => S.kvReg ⟨j.val, by omega⟩) i
  sample := fun i => Fin.cases S.modelSampleLe (fun j => S.kvSampleLe ⟨j.val, by omega⟩) i
  batch := S.batchReg t
  masks := S.batchMasks t
  words := S.batchWords t
  label := S.batchLabelShort t
  pieces := S.pieces
  labels := by
    unfold MultiStackProtocol.allLabels
    rw [List.nodup_cons]
    have hflat : ((List.finRange (t.val + 2)).flatMap fun i =>
        [((S.turnProto t).stack i).label, ((S.turnProto t).stack i).sampleLabel]) =
        S.modelPart.label :: S.modelPart.sampleLabel ::
        ((List.finRange (t.val + 1)).flatMap fun j =>
          [(S.kvPart ⟨j.val, by omega⟩).label, (S.kvPart ⟨j.val, by omega⟩).sampleLabel]) := by
      rw [List.finRange_succ, List.flatMap_cons]
      simp only [turnProto_stack_zero, List.flatMap_map, Function.comp_def, turnProto_stack_succ,
        List.cons_append, List.nil_append]
    rw [hflat]
    have hsubKV : ∀ x ∈ ((List.finRange (t.val + 1)).flatMap fun j =>
        [(S.kvPart ⟨j.val, by omega⟩).label, (S.kvPart ⟨j.val, by omega⟩).sampleLabel]),
        x ∈ S.sessionKVLabels := by
      intro x hx
      obtain ⟨j, _, hx⟩ := List.mem_flatMap.1 hx
      exact List.mem_flatMap.2 ⟨⟨j.val, by omega⟩, List.mem_finRange _, hx⟩
    constructor
    · intro hm
      rcases List.mem_cons.1 hm with h0 | hm
      · exact S.model_not_mem_batch (h0 ▸ List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)
      · rcases List.mem_cons.1 hm with h1 | hm
        · exact S.modelSample_not_mem_batch (h1 ▸ List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)
        · exact S.kv_disjoint_batch (hsubKV _ hm) (List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, fun hm => S.modelSample_not_mem_kv (hsubKV _ hm), ?_⟩
      · rcases List.mem_cons.1 hm with h0 | hm
        · exact S.model_ne_modelSample h0
        · exact S.model_not_mem_kv (hsubKV _ hm)
      · rw [List.nodup_flatMap]
        refine ⟨fun j _ => (List.nodup_flatMap.1 S.kv_nodup).1 ⟨j.val, by omega⟩ (List.mem_finRange _), ?_⟩
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hlt
        have hga : (List.finRange (t.val + 1))[a]'ha = ⟨a, by simpa using ha⟩ := by simp [Fin.ext_iff]
        have hgb : (List.finRange (t.val + 1))[b]'hb = ⟨b, by simpa using hb⟩ := by simp [Fin.ext_iff]
        simp only [Function.onFun, hga, hgb]
        exact S.kv_disjoint_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)


/-! ### The session family for an arbitrary per-turn goal (generalises `sessionFamilySG`) -/

def sessionSpotG (hB : S.BatchSoundGoal goal) (string : List Bytes) (L : Log) (x : Bytes) : Spot S.Name :=
  match (List.finRange T).find? fun t => decide (Starts (S.batch t).label x) with
  | some t => (S.turnRegularG goal hB t).batchSpot string L x
  | none =>
    if Starts S.modelPart.label x then
      S.modelPart.spot string S.modelErrors
        (fun anchor data copy => ∃ N ∈ S.extractW anchor, S.FixesW string data copy N) L x
    else if Starts S.modelPart.sampleLabel x then
      S.modelPart.sampleSpot string S.modelSampleError S.modelErrors
        (fun anchor data copy => ∃ N ∈ S.extractW anchor, S.FixesW string data copy N) L x
    else match (List.finRange T).find? fun j => decide (Starts (S.kvPart j).label x) with
      | some j =>
        (S.kvPart j).spot string (S.kvErrors j)
          (fun anchor data copy => ∃ K ∈ S.extractKV j anchor, S.FixesKV j string data copy K) L x
      | none => match (List.finRange T).find? fun j => decide (Starts (S.kvPart j).sampleLabel x) with
        | some j =>
          (S.kvPart j).sampleSpot string (S.kvSampleError j) (S.kvErrors j)
            (fun anchor data copy => ∃ K ∈ S.extractKV j anchor, S.FixesKV j string data copy K) L x
        | none => ⟨Unit, fun _ => True, .reject, [], []⟩

/-- `sessionFamily` with the goal `goal t` in turn `t`'s batch spot. -/
def sessionFamilyG (hB : S.BatchSoundGoal goal) : Family S.Name where
  X := S.sessionPlaces
  bound := S.maxRound
  start g τ := S.sessionSpotG goal hB (stringAt g S.randomString) τ (site τ)
  string g g' e := by
    have : stringAt g S.randomString = stringAt g' S.randomString :=
      List.map_congr_left fun piece _ => by rw [e _ (use_tagged (by omega) _)]
    simp only [this]

/-! ### Exact `sessionFamily` dispatch lemmas for `batch_sound_in` -/

theorem sessionSpotG_batch (hB : S.BatchSoundGoal goal) (t : Fin T) (string : List Bytes) (L : Log) (st : Bytes) :
    S.sessionSpotG goal hB string L (firstInput (S.batch t).label st) =
      (S.turnRegularG goal hB t).batchSpot string L (firstInput (S.batch t).label st) := by
  unfold sessionSpotG
  rw [S.findBatch_first t st]

theorem sessionSpotG_model (hB : S.BatchSoundGoal goal) (string : List Bytes) (L : Log) (st : Bytes) :
    S.sessionSpotG goal hB string L (firstInput S.modelPart.label st) =
      S.modelPart.spot string S.modelErrors
        (fun anchor data copy => ∃ N ∈ S.extractW anchor, S.FixesW string data copy N) L
        (firstInput S.modelPart.label st) := by
  unfold sessionSpotG
  rw [S.findBatch_none_of_not_batch S.shortModel S.model_not_mem_batch st, if_pos (starts_first _ _)]

theorem sessionSpotG_modelSample (hB : S.BatchSoundGoal goal) (string : List Bytes) (L : Log) (st : Bytes) :
    S.sessionSpotG goal hB string L (firstInput S.modelPart.sampleLabel st) =
      S.modelPart.sampleSpot string S.modelSampleError S.modelErrors
        (fun anchor data copy => ∃ N ∈ S.extractW anchor, S.FixesW string data copy N) L
        (firstInput S.modelPart.sampleLabel st) := by
  unfold sessionSpotG
  have hnm : ¬ Starts S.modelPart.label (firstInput S.modelPart.sampleLabel st) := fun h =>
    S.model_ne_modelSample (eq_of_starts S.shortModel S.shortModelSample h)
  rw [S.findBatch_none_of_not_batch S.shortModelSample S.modelSample_not_mem_batch st,
    if_neg hnm, if_pos (starts_first _ _)]

theorem sessionSpotG_kv (hB : S.BatchSoundGoal goal) (j : Fin T) (string : List Bytes) (L : Log) (st : Bytes) :
    S.sessionSpotG goal hB string L (firstInput (S.kvPart j).label st) =
      (S.kvPart j).spot string (S.kvErrors j)
        (fun anchor data copy => ∃ K ∈ S.extractKV j anchor, S.FixesKV j string data copy K) L
        (firstInput (S.kvPart j).label st) := by
  unfold sessionSpotG
  have hnb : (S.kvPart j).label ∉ S.sessionBatchLabels := fun hm =>
    S.kv_disjoint_batch (List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp⟩) hm
  have hnm : ¬ Starts S.modelPart.label (firstInput (S.kvPart j).label st) := fun h =>
    S.model_not_mem_kv (eq_of_starts S.shortModel (S.shortKV j) h ▸
      List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp⟩)
  have hnms : ¬ Starts S.modelPart.sampleLabel (firstInput (S.kvPart j).label st) := fun h =>
    S.modelSample_not_mem_kv (eq_of_starts S.shortModelSample (S.shortKV j) h ▸
      List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp⟩)
  rw [S.findBatch_none_of_not_batch (S.shortKV j) hnb st, if_neg hnm, if_neg hnms, S.findKV_first j st]

theorem sessionSpotG_kvSample (hB : S.BatchSoundGoal goal) (j : Fin T) (string : List Bytes) (L : Log) (st : Bytes) :
    S.sessionSpotG goal hB string L (firstInput (S.kvPart j).sampleLabel st) =
      (S.kvPart j).sampleSpot string (S.kvSampleError j) (S.kvErrors j)
        (fun anchor data copy => ∃ K ∈ S.extractKV j anchor, S.FixesKV j string data copy K) L
        (firstInput (S.kvPart j).sampleLabel st) := by
  unfold sessionSpotG
  have hnb : (S.kvPart j).sampleLabel ∉ S.sessionBatchLabels := fun hm =>
    S.kv_disjoint_batch (List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp⟩) hm
  have hnm : ¬ Starts S.modelPart.label (firstInput (S.kvPart j).sampleLabel st) := fun h =>
    S.model_not_mem_kv (eq_of_starts S.shortModel (S.shortKVSample j) h ▸
      List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp⟩)
  have hnms : ¬ Starts S.modelPart.sampleLabel (firstInput (S.kvPart j).sampleLabel st) := fun h =>
    S.modelSample_not_mem_kv (eq_of_starts S.shortModelSample (S.shortKVSample j) h ▸
      List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp⟩)
  rw [S.findBatch_none_of_not_batch (S.shortKVSample j) hnb st, if_neg hnm, if_neg hnms,
    S.findKV_sample_none j st, S.findKVSample_first j st]

/-! ## 2. Verdicts read off the proof -/

/-- A verdict reader for every turn: FlashProve 2's `Protocol.verdict outcome slot masks`. -/
abbrev VerdictReader : Type := (t : Fin T) → (S.batch t).Outcome → ℕ → Bytes → Option ℕ

/-- Turn `t`'s protocol for a proof that names the verdict `v`: the client check also tests that the reader gives `v`
at the client's slot and masks. Everything else is turn `t`'s protocol. -/
def turnProtoV (rd : S.VerdictReader) (t : Fin T) (v : ℕ) : MultiStackProtocol (t.val + 2) (TurnSecret t.val) :=
  { S.turnProto t with
    holds := fun textOnly outcome slot masks replyMask prompt output =>
      (S.batch t).holds textOnly outcome slot masks replyMask prompt output && decide (rd t outcome slot masks = some v) }

/-- **FlashProve 2's verdict goal for a turn** (`Protocol.verdictGoal` shape): at a slot whose reply check holds, the
turn's claim holds, and every verdict that the reader gives at the slot's masks is the turn-only verdict of `sg` with
secret `guard`. -/
def verdictGoal (sg : SafeguardRel G) (guard : G) (rd : S.VerdictReader) (t : Fin T) : (S.turnProto t).Goal :=
  fun secrets outcome slot sealed =>
    ∀ prompt, (S.batch t).prompts.sealed prompt = sealed.prompt →
      (S.batch t).holds false outcome slot sealed.masks sealed.replyMask prompt sealed.output →
        TurnStepClaim S.turnLen S.greatest S.spec t secrets prompt sealed.output ∧
        ∀ verdicts : Fin T → ℕ, rd t outcome slot sealed.masks = some (verdicts t) →
          TurnStepClaimSG S.turnLen S.greatest S.spec sg guard verdicts t secrets prompt sealed.output

/-- The per-turn hypothesis with a proof-bound verdict. -/
abbrev BatchSoundV (sg : SafeguardRel G) (guard : G) (rd : S.VerdictReader) : Prop :=
  S.BatchSoundGoal (S.verdictGoal sg guard rd)

variable {S} in
/-- `BatchSoundV` implies PR #50's `batchSound` statement. -/
theorem batchSound_of_V {sg : SafeguardRel G} {guard : G} {rd : S.VerdictReader}
    (hB : S.BatchSoundV sg guard rd) :
    S.BatchSoundGoal fun t => (S.turnProto t).replyGoal (TurnStepClaim S.turnLen S.greatest S.spec t) :=
  fun t string hg options datas copies slots h0 hj =>
    rounds_enforces_mono (fun _ hout secrets hW hKV slot hslot prompt hp hh =>
      (hout secrets hW hKV slot hslot prompt hp hh).1) _ (hB t string hg options datas copies slots h0 hj)

/-- A session proof that names each turn's verdict. -/
structure SessionProofV (T : ℕ) extends SessionProof T where
  verdicts : Fin T → ℕ

/-- The session verifier with verdicts: turn `t` is checked by `turnProtoV rd t (π.verdicts t)`. -/
def verifySessionV (rd : S.VerdictReader) (C_W : Commitment) (π : SessionProofV T) : DeterministicOracleAlgorithm Bool :=
  verifyFin fun t : Fin T =>
    (S.turnProtoV rd t (π.verdicts t)).verify (turnCommits C_W π.kvCommitments t) (π.prompts t) (π.outputs t) (π.files t)

theorem turnProtoV_holds {rd : S.VerdictReader} {t : Fin T} {v : ℕ} {textOnly outcome slot masks replyMask prompt output}
    (h : (S.turnProtoV rd t v).holds textOnly outcome slot masks replyMask prompt output = true) :
    (S.batch t).holds textOnly outcome slot masks replyMask prompt output = true ∧ rd t outcome slot masks = some v := by
  have h' : ((S.batch t).holds textOnly outcome slot masks replyMask prompt output &&
      decide (rd t outcome slot masks = some v)) = true := h
  rw [Bool.and_eq_true, decide_eq_true_iff] at h'
  exact h'

variable (sg : SafeguardRel G) (guard : G) (rd : S.VerdictReader)

/-- **Multi-turn ROM soundness with proof-bound safeguard verdicts.** Except with the stated probability, an accepted
session proof has an extracted model `N` such that every turn satisfies `FullRunSatisfies`, the verdict the proof names
for turn `t` is the safeguard's verdict on the turn under the full run seen from after the history, and, for a
shift-invariant safeguard and non-empty prompt, it is FlashProve 2's whole-conversation verdict. -/
theorem multiTurn_soundV (hB : S.BatchSoundV sg guard rd) (hT : 0 < T) {V : Fin T → ℕ}
    (hv : ∀ (t : Fin T) (v : ℕ) cs prompt output files,
      ((S.turnProtoV rd t v).verify cs prompt output files).asExperimentStep.QueryBound (V t)) :
    ∀ (cq pq : ℕ) (State : Type)
      (committer : Alg (Commitment × State))
      (prover : State → Alg (SessionProofV T)),
      committer.QueryBound cq → (∀ s, (prover s).QueryBound pq) →
      Prob (committer.withQueryLog.bind fun a => (prover a.1.2).bind fun π =>
          (S.verifySessionV rd a.1.1 π).asExperimentStep.bind fun accepted =>
            .done (S.modelPart.extractor S.extractW a.1.1 a.2, π.prompts, π.outputs, π.verdicts, accepted))
        {(extracted, prompts, outputs, verdicts, accepted) |
          accepted = true ∧
          ¬ ∃ N : KL.Eval.Network scheme,
            extracted = some N ∧
            ∀ t : Fin T,
              let hist_t := histOf (fun j => prompts j ++ outputs j) t.val
              FullRunSatisfies (S.spec t) N S.greatest hist_t (prompts t) (outputs t) ∧
                sg guard (runAfter (N.run S.greatest) hist_t) (prompts t) (outputs t) (verdicts t) ∧
                (ShiftInvariant sg → prompts t ≠ [] →
                  WholeVerdict sg guard N S.greatest hist_t (prompts t) (outputs t) (verdicts t))}
        ≤ S.stringError +
          (multiCollisionError (2 * T + 3) (cq + pq + (∑ t : Fin T, V t) + 1) +
            (((cq + pq : ℕ) : ℝ≥0∞) * S.maxRound + ∑ t : Fin T, S.turnTotal t)) := by
  intro cq pq State committer prover hc hp
  let goal := S.verdictGoal sg guard rd
  let Z := S.sessionFamilyG goal hB
  obtain ⟨Φ, Ψ, fair, bound, bad⟩ := Z.fair
    (((cq + pq : ℕ) : ℝ≥0∞) * S.maxRound + ∑ t : Fin T, S.turnTotal t)
  refine (gameN (fun c : Commitment => [c]) (m := 1) (fun _ => by simp)
    S.sessionPlaces_few S.sessionPlaces_zero fair bound
    {g | ¬ S.GoodString (stringAt g S.randomString)}
    (second := prover) (third := fun c π => S.verifySessionV rd c π)
    (res := fun c log π accepted =>
      (S.modelPart.extractor S.extractW c log, π.prompts, π.outputs, π.verdicts, accepted))
    (E := {(extracted, prompts, outputs, verdicts, accepted) |
      accepted = true ∧
      ¬ ∃ N : KL.Eval.Network scheme,
        extracted = some N ∧
        ∀ t : Fin T,
          let hist_t := histOf (fun j => prompts j ++ outputs j) t.val
          FullRunSatisfies (S.spec t) N S.greatest hist_t (prompts t) (outputs t) ∧
            sg guard (runAfter (N.run S.greatest) hist_t) (prompts t) (outputs t) (verdicts t) ∧
            (ShiftInvariant sg → prompts t ≠ [] →
              WholeVerdict sg guard N S.greatest hist_t (prompts t) (outputs t) (verdicts t))})
    hc hp (fun c π => verifyFin_queryBound fun t => hv t _ _ _ _ _)
    fun h C_W log π H good of logged acc ends fine ⟨yes, no⟩ => ?_).trans ?_
  · have hAllYes : ∀ t : Fin T,
        ((S.turnProtoV rd t (π.verdicts t)).verify (turnCommits C_W π.kvCommitments t) (π.prompts t) (π.outputs t)
          (π.files t)).evaluate h = true :=
      verifyFin_evaluate.1 yes
    obtain ⟨hLogTurn, hSumTurn⟩ := verifyFin_logged_and_sum logged
    have hTurn : ∀ t : Fin T,
        ((asks h ((S.turnProtoV rd t (π.verdicts t)).verify (turnCommits C_W π.kvCommitments t) (π.prompts t)
          (π.outputs t) (π.files t))).map (Z.weight (short (fn h)) H)).sum ≤ S.turnTotal t ∧
        ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) →
          ∃ secrets : (∀ i : Fin (t.val + 2), TurnSecret t.val i),
            (∀ i : Fin (t.val + 2),
              ((S.turnProto t).stack i).Under H (turnCommits C_W π.kvCommitments t i)
                (S.turnExt t i) (some (secrets i))) ∧
            TurnStepClaimSG S.turnLen S.greatest S.spec sg guard π.verdicts t secrets (π.prompts t) (π.outputs t)) := by
      intro t
      have htYes := hAllYes t
      have htLog := hLogTurn t
      simp only [MultiStackProtocol.verify, evaluate_bind, evaluate_pure, asks_bind, asks_pure,
        List.append_nil] at htYes htLog ⊢
      obtain ⟨⟨⟩, htYes⟩ := Option.isSome_iff_exists.1 htYes
      have run := Check.does_of_at htYes
      generalize asks h _ = qs at run htLog ⊢
      unfold MultiStackProtocol.checkClient at run
      rw [Check.does_bind] at run
      obtain ⟨⟨root, outcome⟩, q1, q2, r1, r2, rfl⟩ := run
      obtain ⟨l1, l2⟩ := logged_append.1 htLog
      have r1' : Check.Does h ((S.turnProto t).checkBatch (turnCommits C_W π.kvCommitments t) (π.files t))
          (root, outcome) q1 := r1
      have goodKt : Game.Good (S.turnRegularG goal hB t).places H :=
        MultiStackProtocol.good_mono_X (S.turnPlaces_sub_sessionPlaces t) good
      obtain ⟨cost, sound⟩ := (S.turnRegularG goal hB t).batch_sound_in Z good goodKt rfl of
        (not_not.1 fine)
        (fun st _ _ => S.sessionSpotG_batch goal hB t _ _ st)
        (fun i st _ _ => Fin.cases (S.sessionSpotG_model goal hB _ _ st)
          (fun j => S.sessionSpotG_kv goal hB ⟨j.val, by omega⟩ _ _ st) i)
        (fun i st =>
          let hsub := S.turnPlaces_sub_sessionPlaces t
          let hp := (S.turnRegularG goal hB t).stack_places i st
          ⟨hsub _ hp.1, hsub _ hp.2⟩)
        (fun i st _ _ => Fin.cases (S.sessionSpotG_modelSample goal hB _ _ st)
          (fun j => S.sessionSpotG_kvSample goal hB ⟨j.val, by omega⟩ _ _ st) i)
        (fun i st => S.turnPlaces_sub_sessionPlaces t _ ((S.turnRegularG goal hB t).sample_place i st))
        r1' l1
      obtain ⟨quiet, lt, masks, mask, reply, verdict₀, holdsV, full, sealed⟩ :=
        (S.turnProtoV rd t (π.verdicts t)).clientRest_sealed good r2 l2
      obtain ⟨holds, hread⟩ := S.turnProtoV_holds holdsV
      refine ⟨by rwa [List.map_append, List.sum_append, Z.weight_silent _ H quiet, add_zero], fun nb => ?_⟩
      obtain ⟨secrets, options, hunder, hm, all⟩ := sound nb
      have hgoal := all _ lt _ (hm ▸ sealed ((S.turnRegularG goal hB t).words_sealed holds)) _ rfl (full rfl ▸ holds)
      exact ⟨secrets, hunder, hgoal.2 π.verdicts hread⟩
    have hTotalCost : ((asks h (S.verifySessionV rd C_W π)).map (Z.weight (short (fn h)) H)).sum ≤
        ∑ t : Fin T, S.turnTotal t := by
      rw [verifySessionV, hSumTurn]
      exact Finset.sum_le_sum fun t _ => (hTurn t).1
    have spent := (acc _ _ _ (Z.price_le _) (fun _ => Z.price_silent _)
      fun _ => Z.price_le_weight _).trans (add_le_add le_rfl hTotalCost)
    by_contra nbad
    have nb : ∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ := fun τ s b => nbad (bad _ _ τ spent s b)
    choose secrets hunder hstep using fun t : Fin T => (hTurn t).2 nb
    let t0 : Fin T := ⟨0, hT⟩
    let N : KL.Eval.Network scheme := turnModel (secrets t0)
    have hUnderN0 : S.modelPart.Under H C_W S.extractW (some N) := hunder t0 0
    have hExtractN : S.modelPart.extractor S.extractW C_W log = some N := by
      obtain ⟨y0, my0, uy0, heq0⟩ := hUnderN0
      have endedW := ends C_W List.mem_cons_self
      exact (endedW.extractor S.modelPart S.extractW S.modelReg.1 my0 (S.sessionPlaces_seven_model y0 uy0)).trans heq0
    have hSameN : ∀ t : Fin T, turnModel (secrets t) = N := fun t =>
      Option.some.inj (committed_under_unique good (hunder t 0) hUnderN0)
    let K_canon : Fin T → List KV := fun j => turnKV (secrets j) j le_rfl
    have hSameKV : ∀ (t j : Fin T) (hj : j.val ≤ t.val),
        turnKV (secrets t) j hj = K_canon j := fun t j hj => by
      have h1 := hunder t (Fin.succ ⟨j.val, by omega⟩)
      have h2 := hunder j (Fin.succ ⟨j.val, by omega⟩)
      rw [turnProto_stack_succ, turnCommits_succ, turnExt_succ] at h1 h2
      have u1 : (S.kvPart j).Under H (π.kvCommitments j) (S.extractKV j) (some (turnKV (secrets t) j hj)) := h1
      have u2 : (S.kvPart j).Under H (π.kvCommitments j) (S.extractKV j) (some (K_canon j)) := h2
      exact Option.some.inj (committed_under_unique good u1 u2)
    refine no ⟨N, hExtractN, fun t => ?_⟩
    have h := multiTurn_claimSG N K_canon secrets hSameN hSameKV hstep t
    dsimp only
    exact ⟨h.1, h.2, fun hS hp => (hS guard (N.run S.greatest) _ (π.prompts t) (π.outputs t) (π.verdicts t) hp).1 h.2⟩
  · have s := (lintegral_string S.pieces fun s => ¬ S.GoodString s).le.trans S.stringChance
    exact add_le_add (le_trans (le_of_eq (by congr!)) s) le_rfl

end KVSession

end KVSound
