/- KVSound/ExportSat.lean: the export rule's premises can hold together (a sanity check, not a
   model run): the world that is the mask at the mask's name and 0 elsewhere is `Based` on the
   mask's data and satisfies the export rules of any layer, for a stack named apart from the mask. -/
import KVSound.ExportRule

namespace KVSound.Export
open KL KL.Spec
open KL.Ten (Dims)

def maskWorld (rows : List (ℕ × ℕ)) (real : ℕ) : World := fun n l => if n = maskNm then maskOf rows real l else 0

theorem maskWorld_based [Dims] (B : Batch) (rows : List (ℕ × ℕ)) (real : ℕ) : Based [maskData B rows real] (maskWorld rows real) where
  small n l := by
    unfold maskWorld; split_ifs
    · rcases maskOf_mem (rows := rows) (real := real) l with h | h <;> rw [h] <;> unfold prime <;> norm_num
    · unfold prime; norm_num
  data q hq l _ := by simp only [List.mem_singleton] at hq; subst hq; simp [maskWorld, maskData]

theorem maskWorld_rules [Dims] (B : Batch) (rows : List (ℕ × ℕ)) (real : ℕ) (stk : String → Nm) (hstk : ∀ key, stk key ≠ maskNm) (i : ℕ) :
    (exportRules B stk i).Hold (maskWorld rows real) := fun e _ =>
  ⟨fun x hx => by
    simp only [exportRules, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [exportRule, Ex.val, maskWorld, hstk, show ∀ key, (⟨.cell, i, key⟩ : Nm) ≠ maskNm from fun key h => by cases h], nofun, nofun⟩

end KVSound.Export
