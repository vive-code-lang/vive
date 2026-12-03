-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals
import Vive.Core.Methods

/-! Registration of byte literal regions and inherited method promises
    follows body checking. Erasing just those fields recovers the entire
    sequence of checked procedures preceding registration. -/

namespace Vive.Core.Admission

def unpool (s : Slot) :=
  match s.byteLiteral with
  | none => s
  | some lit => {s with byteSource := some (.literal {lit with region := 0})}

def beforePromising (d : Proc) := {d with locals := d.locals.map unpool,deadlockFree := false}

def undecorated (q : CheckedProc) := {q with decl := beforePromising q.decl}

private theorem keeps {s : Slot} (hit : s.byteLiteral = some lit) :
    unpool {s with byteSource := some (.literal {lit with region := i})} = unpool s := by
  simp only [unpool,hit]
  rfl

private theorem collects (xs : List α) (f : α → β) (out : σ → Array α) (step : α → σ → Id (ForInStep σ))
    (one : ∀ a z, ∃ w, step a z = .yield w ∧ (out w).toList.map f = (out z).toList.map f ++ [f a]) (z : σ) :
    (out (forIn xs z step).run).toList.map f = (out z).toList.map f ++ xs.map f := by
  induction xs generalizing z with
  | nil => simp [Id.run]
  | cons a xs ih =>
    obtain ⟨w,eq,initial⟩ := one a z
    rw [List.forIn_cons,eq]
    change (out (forIn xs w step).run).toList.map f = _
    rw [ih,initial]
    simp

private abbrev Pool := Array (Array UInt8)

private abbrev Buffer (α : Type) := MProd Pool (Array α)

private theorem filled (xs : List α) (f : α → β) (step : α → Buffer α → Id (ForInStep (Buffer α))) (z : Pool)
    (one : ∀ a buf, ∃ w, step a buf = .yield w ∧ w.2.toList.map f = buf.2.toList.map f ++ [f a]) :
    (forIn xs ⟨z,#[]⟩ step).run.2.toList.map f = xs.map f :=
  collects xs f (·.2) step one ⟨z,#[]⟩

theorem intern_undecorated (p : Checked) :
    (ByteLiterals.intern p).procs.map undecorated = p.procs.map undecorated := by
  unfold ByteLiterals.intern
  split
  · simp only [pure_bind]
    generalize h : (forIn p.procs _ _ : Id (Buffer CheckedProc)) = result
    change result.run.2.toList.map undecorated = _
    rw [← h]
    apply filled
    intro proc buf
    split
    · exact ⟨_,rfl,by simp⟩
    generalize hl : (forIn proc.decl.locals _ _ : Id (Buffer Slot)) = locals
    have pool : locals.run.2.toList.map unpool = proc.decl.locals.map unpool := by
      rw [← hl]
      apply filled
      intro slot state
      split
      · rename_i lit eq
        split <;> exact ⟨_,rfl,by simp [keeps eq]⟩
      · exact ⟨_,rfl,by simp⟩
    exact ⟨_,rfl,by simp [undecorated,beforePromising] at *; exact pool⟩
  · rfl

theorem inherit_undecorated (p : Checked) :
    (Methods.inheritPromises p).procs.map undecorated = p.procs.map undecorated := by
  unfold Methods.inheritPromises
  split <;> try rfl
  simp only [pure_bind]
  split <;> try rfl
  simp only [Id.run,bind,pure,List.map_map]
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply]
  split <;> rfl

end Vive.Core.Admission
