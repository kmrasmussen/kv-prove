/-
KVSound/SafeguardSession.lean: PR #50's ROM multi-turn theorem with the safeguard verdict in each turn's claim.

`KVSession.BatchSoundSG` says each turn's batch enforces `TurnStepClaimSG` (PR #50's `TurnStepClaim` and the
turn-only safeguard verdict, `KVSound/Safeguard.lean`) instead of `TurnStepClaim`; it implies PR #50's `batchSound`
(`batchSound_of`). `KVSessionSG` packages a session with it. `multiTurn_soundSG` is
`multiTurn_sound` with the stronger conclusion: besides `FullRunSatisfies`, every turn's safeguard verdict holds of the
full-conversation run seen from after the history, and, for a shift-invariant safeguard and a non-empty prompt, it is
FlashProve 2's whole-conversation verdict (`WholeVerdict`).

Scope (honest): the safeguard's secret `guard` is a public parameter of the session, not a committed and extracted
stack: each turn's `MultiStackProtocol` still has `t + 2` stacks (model, KV caches). Committing the safeguard as a
stack `t + 2` with its own extractor is the remaining step. As in PR #50, `BatchSoundSG` and the other per-turn
hypotheses are assumed, and `allSessionLabelsNodup` is false for the current prover.
-/
import KVSound.Safeguard

noncomputable section
open scoped Classical ENNReal

namespace KVSound
open VerifiableInference FlashProve.Compiler HashCore.Game
open HashCore hiding Bytes
open KL.Eval.Transformer
open MeasureTheory

namespace KVSession
variable {T : ℕ} {G : Type} (S : KVSession T)

/-- **The per-turn hypothesis with a safeguard**: each turn's batch enforces `TurnStepClaimSG` (PR #50's claim and the
turn-only safeguard verdict `verdict t` of `sg` with secret `guard`). It replaces `batchSound`. -/
def BatchSoundSG (sg : SafeguardRel G) (guard : G) (verdict : Fin T → ℕ) : Prop :=
  ∀ (t : Fin T) (string : List Bytes), S.GoodString string → ∀ (options : Bytes)
    (datas : Fin (t.val + 2) → Bytes × Bytes) (copies : Fin (t.val + 2) → Oracle) (slots : ℕ → Sealed),
    S.modelPart.copy.2.Holds (copies 0) →
    (∀ j : Fin (t.val + 1), (S.kvPart ⟨j.val, by omega⟩).copy.2.Holds (copies j.succ)) →
    ((S.batch t).rounds string options datas).Enforces
      (fun outcome => ∀ secrets : (∀ i : Fin (t.val + 2), TurnSecret t.val i),
        S.FixesW string (datas 0) (copies 0) (turnModel secrets) →
        (∀ j : Fin (t.val + 1),
          S.FixesKV ⟨j.val, by omega⟩ string (datas j.succ) (copies j.succ) (secrets j.succ)) →
        ∀ slot < (S.batch t).slots,
          (sessionTurnProtocol S.randomString S.modelPart S.kvPart t (S.batch t)).replyGoal
            (TurnStepClaimSG S.turnLen S.greatest S.spec sg guard verdict t) secrets outcome slot (slots slot))
      (List.ofFn fun i : Fin (t.val + 2) =>
        (((sessionTurnProtocol S.randomString S.modelPart S.kvPart t (S.batch t)).stack i).copy.1, copies i))
      (S.batchErrors t options)

variable {S} {sg : SafeguardRel G} {guard : G} {verdict : Fin T → ℕ}

/-- `BatchSoundSG` implies PR #50's `batchSound` statement (the plain claim is the first half). -/
theorem batchSound_of (hSG : S.BatchSoundSG sg guard verdict) (t : Fin T) (string : List Bytes)
    (hg : S.GoodString string) (options : Bytes)
    (datas : Fin (t.val + 2) → Bytes × Bytes) (copies : Fin (t.val + 2) → Oracle) (slots : ℕ → Sealed)
    (h0 : S.modelPart.copy.2.Holds (copies 0))
    (hj : ∀ j : Fin (t.val + 1), (S.kvPart ⟨j.val, by omega⟩).copy.2.Holds (copies j.succ)) :
    ((S.batch t).rounds string options datas).Enforces
      (fun outcome => ∀ secrets : (∀ i : Fin (t.val + 2), TurnSecret t.val i),
        S.FixesW string (datas 0) (copies 0) (turnModel secrets) →
        (∀ j : Fin (t.val + 1),
          S.FixesKV ⟨j.val, by omega⟩ string (datas j.succ) (copies j.succ) (secrets j.succ)) →
        ∀ slot < (S.batch t).slots,
          (sessionTurnProtocol S.randomString S.modelPart S.kvPart t (S.batch t)).replyGoal
            (TurnStepClaim S.turnLen S.greatest S.spec t) secrets outcome slot (slots slot))
      (List.ofFn fun i : Fin (t.val + 2) =>
        (((sessionTurnProtocol S.randomString S.modelPart S.kvPart t (S.batch t)).stack i).copy.1, copies i))
      (S.batchErrors t options) :=
  rounds_enforces_mono
    (fun _ hout secrets hW hKV slot hslot prompt hp hh => (hout secrets hW hKV slot hslot prompt hp hh).1) _
    (hSG t string hg options datas copies slots h0 hj)

variable (S) (sg guard verdict)

def turnRBRSG (hSG : S.BatchSoundSG sg guard verdict) (t : Fin T) :
    (S.turnProto t).RoundByRound (S.turnExt t)
      ((S.turnProto t).replyGoal (TurnStepClaimSG S.turnLen S.greatest S.spec sg guard verdict t)) (S.turnErr t) where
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
    have hbase := hSG t string hg options datas copies slots (hcopies 0) (fun j => hcopies j.succ)
    exact rounds_enforces_mono
      (fun outcome hout secrets hfix slot hslot => hout secrets (hfix 0) (fun j => hfix j.succ) slot hslot)
      _ hbase


theorem turnRegularSG (hSG : S.BatchSoundSG sg guard verdict) (t : Fin T) :
    (S.turnRBRSG sg guard verdict hSG t).Regular where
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


/-! ### The session family with the safeguard claim (copy of PR #50's `sessionSpot` / `sessionFamily`) -/

def sessionSpotSG (hSG : S.BatchSoundSG sg guard verdict) (string : List Bytes) (L : Log) (x : Bytes) : Spot S.Name :=
  match (List.finRange T).find? fun t => decide (Starts (S.batch t).label x) with
  | some t => (S.turnRegularSG sg guard verdict hSG t).batchSpot string L x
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

/-- `sessionFamily` with the safeguard claim in every turn's batch spot. -/
def sessionFamilySG (hSG : S.BatchSoundSG sg guard verdict) : Family S.Name where
  X := S.sessionPlaces
  bound := S.maxRound
  start g τ := S.sessionSpotSG sg guard verdict hSG (stringAt g S.randomString) τ (site τ)
  string g g' e := by
    have : stringAt g S.randomString = stringAt g' S.randomString :=
      List.map_congr_left fun piece _ => by rw [e _ (use_tagged (by omega) _)]
    simp only [this]

/-! ### Exact `sessionFamily` dispatch lemmas for `batch_sound_in` -/

theorem sessionSpotSG_batch (hSG : S.BatchSoundSG sg guard verdict) (t : Fin T) (string : List Bytes) (L : Log) (st : Bytes) :
    S.sessionSpotSG sg guard verdict hSG string L (firstInput (S.batch t).label st) =
      (S.turnRegularSG sg guard verdict hSG t).batchSpot string L (firstInput (S.batch t).label st) := by
  unfold sessionSpotSG
  rw [S.findBatch_first t st]

theorem sessionSpotSG_model (hSG : S.BatchSoundSG sg guard verdict) (string : List Bytes) (L : Log) (st : Bytes) :
    S.sessionSpotSG sg guard verdict hSG string L (firstInput S.modelPart.label st) =
      S.modelPart.spot string S.modelErrors
        (fun anchor data copy => ∃ N ∈ S.extractW anchor, S.FixesW string data copy N) L
        (firstInput S.modelPart.label st) := by
  unfold sessionSpotSG
  rw [S.findBatch_none_of_not_batch S.shortModel S.model_not_mem_batch st, if_pos (starts_first _ _)]

theorem sessionSpotSG_modelSample (hSG : S.BatchSoundSG sg guard verdict) (string : List Bytes) (L : Log) (st : Bytes) :
    S.sessionSpotSG sg guard verdict hSG string L (firstInput S.modelPart.sampleLabel st) =
      S.modelPart.sampleSpot string S.modelSampleError S.modelErrors
        (fun anchor data copy => ∃ N ∈ S.extractW anchor, S.FixesW string data copy N) L
        (firstInput S.modelPart.sampleLabel st) := by
  unfold sessionSpotSG
  have hnm : ¬ Starts S.modelPart.label (firstInput S.modelPart.sampleLabel st) := fun h =>
    S.model_ne_modelSample (eq_of_starts S.shortModel S.shortModelSample h)
  rw [S.findBatch_none_of_not_batch S.shortModelSample S.modelSample_not_mem_batch st,
    if_neg hnm, if_pos (starts_first _ _)]

theorem sessionSpotSG_kv (hSG : S.BatchSoundSG sg guard verdict) (j : Fin T) (string : List Bytes) (L : Log) (st : Bytes) :
    S.sessionSpotSG sg guard verdict hSG string L (firstInput (S.kvPart j).label st) =
      (S.kvPart j).spot string (S.kvErrors j)
        (fun anchor data copy => ∃ K ∈ S.extractKV j anchor, S.FixesKV j string data copy K) L
        (firstInput (S.kvPart j).label st) := by
  unfold sessionSpotSG
  have hnb : (S.kvPart j).label ∉ S.sessionBatchLabels := fun hm =>
    S.kv_disjoint_batch (List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp⟩) hm
  have hnm : ¬ Starts S.modelPart.label (firstInput (S.kvPart j).label st) := fun h =>
    S.model_not_mem_kv (eq_of_starts S.shortModel (S.shortKV j) h ▸
      List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp⟩)
  have hnms : ¬ Starts S.modelPart.sampleLabel (firstInput (S.kvPart j).label st) := fun h =>
    S.modelSample_not_mem_kv (eq_of_starts S.shortModelSample (S.shortKV j) h ▸
      List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp⟩)
  rw [S.findBatch_none_of_not_batch (S.shortKV j) hnb st, if_neg hnm, if_neg hnms, S.findKV_first j st]

theorem sessionSpotSG_kvSample (hSG : S.BatchSoundSG sg guard verdict) (j : Fin T) (string : List Bytes) (L : Log) (st : Bytes) :
    S.sessionSpotSG sg guard verdict hSG string L (firstInput (S.kvPart j).sampleLabel st) =
      (S.kvPart j).sampleSpot string (S.kvSampleError j) (S.kvErrors j)
        (fun anchor data copy => ∃ K ∈ S.extractKV j anchor, S.FixesKV j string data copy K) L
        (firstInput (S.kvPart j).sampleLabel st) := by
  unfold sessionSpotSG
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

theorem multiTurn_soundSG (hSG : S.BatchSoundSG sg guard verdict) (hT : 0 < T) {V : Fin T → ℕ}
    (hv : ∀ (t : Fin T) cs prompt output files,
      ((S.turnProto t).verify cs prompt output files).asExperimentStep.QueryBound (V t)) :
    ∀ (cq pq : ℕ) (State : Type)
      (committer : Alg (Commitment × State))
      (prover : State → Alg (SessionProof T)),
      committer.QueryBound cq → (∀ s, (prover s).QueryBound pq) →
      Prob (committer.withQueryLog.bind fun a => (prover a.1.2).bind fun π =>
          (S.verifySession a.1.1 π).asExperimentStep.bind fun accepted =>
            .done (S.modelPart.extractor S.extractW a.1.1 a.2, π.prompts, π.outputs, accepted))
        {(extracted, prompts, outputs, accepted) |
          accepted = true ∧
          ¬ ∃ N : KL.Eval.Network scheme,
            extracted = some N ∧
            ∀ t : Fin T,
              let hist_t := histOf (fun j => prompts j ++ outputs j) t.val
              FullRunSatisfies (S.spec t) N S.greatest hist_t (prompts t) (outputs t) ∧
                sg guard (runAfter (N.run S.greatest) hist_t) (prompts t) (outputs t) (verdict t) ∧
                (ShiftInvariant sg → prompts t ≠ [] →
                  WholeVerdict sg guard N S.greatest hist_t (prompts t) (outputs t) (verdict t))}
        ≤ S.stringError +
          (multiCollisionError (2 * T + 3) (cq + pq + (∑ t : Fin T, V t) + 1) +
            (((cq + pq : ℕ) : ℝ≥0∞) * S.maxRound + ∑ t : Fin T, S.turnTotal t)) := by
  intro cq pq State committer prover hc hp
  obtain ⟨Φ, Ψ, fair, bound, bad⟩ := (S.sessionFamilySG sg guard verdict hSG).fair
    (((cq + pq : ℕ) : ℝ≥0∞) * S.maxRound + ∑ t : Fin T, S.turnTotal t)
  refine (gameN (fun c : Commitment => [c]) (m := 1) (fun _ => by simp)
    S.sessionPlaces_few S.sessionPlaces_zero fair bound
    {g | ¬ S.GoodString (stringAt g S.randomString)}
    (second := prover) (third := fun c π => S.verifySession c π)
    (res := fun c log π accepted =>
      (S.modelPart.extractor S.extractW c log, π.prompts, π.outputs, accepted))
    (E := {(extracted, prompts, outputs, accepted) |
      accepted = true ∧
      ¬ ∃ N : KL.Eval.Network scheme,
        extracted = some N ∧
        ∀ t : Fin T,
          let hist_t := histOf (fun j => prompts j ++ outputs j) t.val
          FullRunSatisfies (S.spec t) N S.greatest hist_t (prompts t) (outputs t) ∧
            sg guard (runAfter (N.run S.greatest) hist_t) (prompts t) (outputs t) (verdict t) ∧
            (ShiftInvariant sg → prompts t ≠ [] →
              WholeVerdict sg guard N S.greatest hist_t (prompts t) (outputs t) (verdict t))})
    hc hp (fun c π => verifyFin_queryBound fun t => hv t _ _ _ _)
    fun h C_W log π H good of logged acc ends fine ⟨yes, no⟩ => ?_).trans ?_
  · have hAllYes : ∀ t : Fin T,
        ((S.turnProto t).verify (turnCommits C_W π.kvCommitments t) (π.prompts t) (π.outputs t) (π.files t)).evaluate h = true :=
      verifyFin_evaluate.1 yes
    obtain ⟨hLogTurn, hSumTurn⟩ := verifyFin_logged_and_sum logged
    -- Apply `batch_sound_in` + `clientRest_sealed` to EACH turn `t : Fin T` inside the SAME good log `H`!
    have hTurn : ∀ t : Fin T,
        ((asks h ((S.turnProto t).verify (turnCommits C_W π.kvCommitments t) (π.prompts t) (π.outputs t) (π.files t))).map
          ((S.sessionFamilySG sg guard verdict hSG).weight (short (fn h)) H)).sum ≤ S.turnTotal t ∧
        ((∀ τ, τ <:+ H → ¬ (S.sessionFamilySG sg guard verdict hSG).Bad (short (fn h)) τ) →
          ∃ secrets : (∀ i : Fin (t.val + 2), TurnSecret t.val i),
            (∀ i : Fin (t.val + 2),
              ((S.turnProto t).stack i).Under H (turnCommits C_W π.kvCommitments t i)
                (S.turnExt t i) (some (secrets i))) ∧
            TurnStepClaimSG S.turnLen S.greatest S.spec sg guard verdict t secrets (π.prompts t) (π.outputs t)) := by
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
      have goodKt : Game.Good (S.turnRegularSG sg guard verdict hSG t).places H :=
        MultiStackProtocol.good_mono_X (S.turnPlaces_sub_sessionPlaces t) good
      obtain ⟨cost, sound⟩ := (S.turnRegularSG sg guard verdict hSG t).batch_sound_in (S.sessionFamilySG sg guard verdict hSG) good goodKt rfl of
        (not_not.1 fine)
        (fun st _ _ => S.sessionSpotSG_batch sg guard verdict hSG t _ _ st)
        (fun i st _ _ => Fin.cases (S.sessionSpotSG_model sg guard verdict hSG _ _ st)
          (fun j => S.sessionSpotSG_kv sg guard verdict hSG ⟨j.val, by omega⟩ _ _ st) i)
        (fun i st =>
          let hsub := S.turnPlaces_sub_sessionPlaces t
          let hp := (S.turnRegularSG sg guard verdict hSG t).stack_places i st
          ⟨hsub _ hp.1, hsub _ hp.2⟩)
        (fun i st _ _ => Fin.cases (S.sessionSpotSG_modelSample sg guard verdict hSG _ _ st)
          (fun j => S.sessionSpotSG_kvSample sg guard verdict hSG ⟨j.val, by omega⟩ _ _ st) i)
        (fun i st => S.turnPlaces_sub_sessionPlaces t _ ((S.turnRegularSG sg guard verdict hSG t).sample_place i st))
        r1 l1
      obtain ⟨quiet, lt, masks, mask, reply, verdict₀, holds, full, sealed⟩ :=
        (S.turnProto t).clientRest_sealed good r2 l2
      refine ⟨by rwa [List.map_append, List.sum_append, (S.sessionFamilySG sg guard verdict hSG).weight_silent _ H quiet, add_zero],
        fun nb => ?_⟩
      obtain ⟨secrets, options, hunder, hm, all⟩ := sound nb
      exact ⟨secrets, hunder, all _ lt _ (hm ▸ sealed ((S.turnRegularSG sg guard verdict hSG t).words_sealed holds)) _ rfl (full rfl ▸ holds)⟩
    have hTotalCost : ((asks h (S.verifySession C_W π)).map ((S.sessionFamilySG sg guard verdict hSG).weight (short (fn h)) H)).sum ≤
        ∑ t : Fin T, S.turnTotal t := by
      rw [verifySession, hSumTurn]
      exact Finset.sum_le_sum fun t _ => (hTurn t).1
    have spent := (acc _ _ _ ((S.sessionFamilySG sg guard verdict hSG).price_le _) (fun _ => (S.sessionFamilySG sg guard verdict hSG).price_silent _)
      fun _ => (S.sessionFamilySG sg guard verdict hSG).price_le_weight _).trans (add_le_add le_rfl hTotalCost)
    by_contra nbad
    have nb : ∀ τ, τ <:+ H → ¬ (S.sessionFamilySG sg guard verdict hSG).Bad (short (fn h)) τ := fun τ s b => nbad (bad _ _ τ spent s b)
    -- Extract every turn's secrets from `hTurn t`
    choose secrets hunder hstep using fun t : Fin T => (hTurn t).2 nb
    -- 1. Extract the SINGLE model `N` from turn 0 and prove `modelPart.extractor extractW C_W log = some N`
    let t0 : Fin T := ⟨0, hT⟩
    let N : KL.Eval.Network scheme := turnModel (secrets t0)
    have hUnderN0 : S.modelPart.Under H C_W S.extractW (some N) := hunder t0 0
    have hExtractN : S.modelPart.extractor S.extractW C_W log = some N := by
      obtain ⟨y0, my0, uy0, heq0⟩ := hUnderN0
      have endedW := ends C_W List.mem_cons_self
      exact (endedW.extractor S.modelPart S.extractW S.modelReg.1 my0 (S.sessionPlaces_seven_model y0 uy0)).trans heq0
    -- 2. Cross-turn model binding: EVERY turn `t` extracted the EXACT SAME model `N` (by ROM `Good.pre`)!
    have hSameN : ∀ t : Fin T, turnModel (secrets t) = N := fun t =>
      Option.some.inj (committed_under_unique good (hunder t 0) hUnderN0)
    -- 3. Define the canonical exported KV cache `K_canon j` from turn `j`'s export stack (`j + 1`)
    let K_canon : Fin T → List KV := fun j => turnKV (secrets j) j le_rfl
    -- 4. Cross-turn KV commitment binding (PROVED from ROM `Good.pre`, NOT assumed!):
    --    For EVERY turn `t` and EVERY past/current KV index `j ≤ t`,
    --    the KV cache read by turn `t` at stack `j + 1` EQUALS `K_canon j` exported at turn `j`!
    have hSameKV : ∀ (t j : Fin T) (hj : j.val ≤ t.val),
        turnKV (secrets t) j hj = K_canon j := fun t j hj => by
      have h1 := hunder t (Fin.succ ⟨j.val, by omega⟩)
      have h2 := hunder j (Fin.succ ⟨j.val, by omega⟩)
      rw [turnProto_stack_succ, turnCommits_succ, turnExt_succ] at h1 h2
      have u1 : (S.kvPart j).Under H (π.kvCommitments j) (S.extractKV j) (some (turnKV (secrets t) j hj)) := h1
      have u2 : (S.kvPart j).Under H (π.kvCommitments j) (S.extractKV j) (some (K_canon j)) := h2
      exact Option.some.inj (committed_under_unique good u1 u2)
    -- 5. The algebraic composition with the safeguard (`multiTurn_claimSG`).
    refine no ⟨N, hExtractN, fun t => ?_⟩
    have h := multiTurn_claimSG N K_canon secrets hSameN hSameKV hstep t
    dsimp only
    exact ⟨h.1, h.2, fun hS hp => (hS guard (N.run S.greatest) _ (π.prompts t) (π.outputs t) (verdict t) hp).1 h.2⟩
  · have s := (lintegral_string S.pieces fun s => ¬ S.GoodString s).le.trans S.stringChance
    exact add_le_add (le_trans (le_of_eq (by congr!)) s) le_rfl

end KVSession

/-- A `KVSession` packaged with a safeguard and the per-turn hypothesis `BatchSoundSG`. -/
structure KVSessionSG (T : ℕ) (G : Type) extends KVSession T where
  sg : SafeguardRel G
  guard : G
  verdict : Fin T → ℕ
  batchSoundSG : toKVSession.BatchSoundSG sg guard verdict

end KVSound
