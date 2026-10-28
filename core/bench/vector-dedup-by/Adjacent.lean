import Vive.Values.Compaction

namespace Vive.Std.VectorDedup
open Vive.Values

/-- The comparison has two vacancies, including the one holding the earlier element. -/
theorem take_later (prior : Array α) (holes : Nat) (later : α) (suffix : List α) :
    (Compaction.mk prior (holes+1) (later::suffix)).next =
      some (later, Compaction.mk prior (holes+2) suffix) := rfl

/-- An equal decision omits the caller-held later value. The mutated earlier value
    and the untouched suffix survive an immediate finish on the same backing. -/
theorem finish_equal (prior : Array α) (holes : Nat) (earlier : α) (suffix : List α) :
    ∃ restored, (Compaction.mk prior (holes+2) suffix).keep earlier = some restored ∧
      restored.finishLoop restored.unread.length = some (prior.toList ++ earlier::suffix).toArray := by
  refine ⟨Compaction.mk (prior.push earlier) (holes+1) suffix, ?_, ?_⟩
  · simp [Compaction.keep]
  · rw [Compaction.finishLoop_contents]
    simp [Compaction.finish,Compaction.contents,List.append_assoc]

/-- Distinct and explicitly interrupted decisions restore both current values
    in source order, including after any number of earlier removals. -/
theorem finish_distinct (prior : Array α) (holes : Nat) (earlier later : α) (suffix : List α) :
    ∃ first last, (Compaction.mk prior (holes+2) suffix).keep earlier = some first ∧
      first.keep later = some last ∧ last.finishLoop last.unread.length =
        some (prior.toList ++ earlier::later::suffix).toArray := by
  refine ⟨Compaction.mk (prior.push earlier) (holes+1) suffix,
    Compaction.mk ((prior.push earlier).push later) holes suffix, ?_, ?_, ?_⟩
  · simp [Compaction.keep]
  · simp [Compaction.keep]
  · rw [Compaction.finishLoop_contents]
    simp [Compaction.finish,Compaction.contents,List.append_assoc]

#print axioms take_later
#print axioms finish_equal
#print axioms finish_distinct
end Vive.Std.VectorDedup
