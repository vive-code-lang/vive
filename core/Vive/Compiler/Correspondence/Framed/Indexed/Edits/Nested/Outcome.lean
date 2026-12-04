-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested.Choice

/-! The selected result includes the worker's machine-word size
    guard. For any buffer with representable length it agrees with
    direct path selection, on either exit. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
open Core Reference
open Workers (Input Resulting)

def Plan.ordinals (a : Plan) (x : Input) := Workers.ords x.numbers a.path
def Outcome (a : Plan) (x : Input) (ok : Bool) (next old : Reference.Value) :=
  if a.permits x then Resulting x.storage x.item (a.ordinals x) ok next old
  else ok = false ∧ next = x.storage ∧ old = x.item

theorem Chosen.result {t : Trial} {y : t.Given} (h : Chosen t a x y) :
    Outcome a x t.ok (t.next.value x.env) (t.old.value x.env) := by
  have spec := t.described y
  rw [h.input,h.path] at spec
  have before := spec.holder
  unfold Outcome Trial.ok Trial.next Trial.old
  rw [←h.allowed]
  cases t.allowed <;> simp only [Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte,true_and]
  · exact ⟨before,rfl⟩
  · exact spec.result

variable {a : Plan} {x : Input} {next old : Reference.Value}

theorem Outcome.accepted (s : Outcome a x ok next old) :
    ok = (a.permits x && (select x.storage (a.ordinals x)).isSome) := by
  cases h : a.permits x <;> simp only [Outcome,h,Bool.false_eq_true,↓reduceIte] at s
  · exact s.1
  · exact s.accepted

theorem Outcome.changed (s : Outcome a x true next old) :
    replace x.storage x.item (a.ordinals x) = some (next,old) := by
  unfold Outcome at s
  split at s
  · exact s
  · cases s.1

theorem Outcome.refused (s : Outcome a x false next old) : next = x.storage ∧ old = x.item := by
  unfold Outcome at s
  split at s <;> exact s.2

theorem Outcome.others (s : Outcome a x ok next old) (other : Disjoint j (a.ordinals x)) :
    select next j = select x.storage j := by
  unfold Outcome at s
  split at s
  · exact s.others other
  · rw [s.2.1]

theorem Outcome.exact (s : Outcome a x ok next old) (known : a.buffered = true → x.isBuffer ∧ x.cells.size < UInt64.size) :
    Resulting x.storage x.item (a.ordinals x) ok next old := by
  unfold Outcome at s
  split at s
  · exact s
  · rename_i fail
    have buf : a.buffered = true := by cases h : a.buffered <;> simp_all [Plan.permits]
    obtain ⟨arr,fit⟩ := known buf
    have bound : ¬x.first a.key < x.cells.size := by simpa [Plan.permits,buf,Input.index fit] using fail
    obtain ⟨rfl,rfl,rfl⟩ := s
    refine ⟨?_,rfl,rfl⟩
    change (cell? x.storage (x.first a.key)).bind _ = none
    rw [arr,cell?,Array.getElem?_eq_none (Nat.le_of_not_gt bound)]
    rfl

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
