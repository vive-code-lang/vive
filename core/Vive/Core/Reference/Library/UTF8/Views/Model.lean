-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Views.Plan
import Vive.Core.Reference.Library.UTF8.Views.Boundary
import Vive.Core.Reference.Library.Collection.Laws.Iterator
import Vive.Core.Reference.Library.UTF8.Window.Test

/-! Interpret a checked window by its exact sequence of octets,
    independent of the backing representation. Boundary predicates
    are measured against the original string. -/
namespace Vive.Core.Reference.Library.UTF8

namespace Views

open Collection
open Plan (left right)
def bytes (f : Form) (r : Input) : UTF8.Octets :=
  if f=.borrowed then Bytes.byte r.mem (r.store Plan.raw) else Collection.Octets.at_ (Plan.bytes.view r)
def total (f : Form) (r : Input) := (Plan.root f).len r
def edge (f : Form) (r : Input) := Boundary (bytes f r) (total f r)
instance (f r i) : Decidable (edge f r i) := inferInstanceAs (Decidable (Boundary _ _ _))
def count (r : Input) := index r right-index r left
def accepted (f : Form) (r : Input) (i : Nat) := i≤count r ∧ edge f r (index r left+i)
instance (f r i) : Decidable (accepted f r i) := inferInstanceAs (Decidable (_ ∧ _))
def bounded (f : Form) (r : Input) := total f r < 2^64
structure Fits (f : Form) (r : Input) : Prop where
  bound : bounded f r
  order : index r left≤index r right
  first : edge f r (index r left)
  last : edge f r (index r right)

variable {f : Form} {r : Input}
theorem Fits.end_ (h : Fits f r) : index r right≤total f r := h.last.fits
theorem Fits.size (h : Fits f r) : index r Plan.width=count r := Laws.sub _ h.order
theorem Fits.absolute (h : Fits f r) (le : index r i≤count r) : index r (Plan.absolute i)=index r left+index r i := by
  apply Laws.add
  have := h.order
  have := h.end_
  have b : total f r<2^64 := h.bound
  unfold count at le; omega
def sequence (f : Form) (r : Input) := next (bytes f r) (index r left)
def valid (f : Form) (r : Input) := Clean (bytes f r) (total f r)
theorem Fits.clean (h : Fits f r) (g : valid f r) : Clean (sequence f r) (count r) := g.part h.first h.last h.order
theorem Fits.boundary (h : Fits f r) (i : Nat) : accepted f r i ↔ Boundary (sequence f r) (count r) i := by
  have le := h.order
  have fit := h.end_
  by_cases eq : i=count r
  · have same : index r left+i=index r right := by unfold count at eq; omega
    exact ⟨fun _ => .inl eq,fun _ => ⟨Nat.le_of_eq eq,same ▸ h.last⟩⟩
  by_cases lt : i<count r
  · have inside : index r left+i<total f r := by unfold count at lt; omega
    simp [accepted,edge,Boundary,sequence,next,lt,Nat.le_of_lt lt,eq,inside,Nat.ne_of_lt inside]
  · have big : ¬i≤count r := by omega
    simp [accepted,big,Boundary,eq,lt]
theorem Fits.parts (h : Fits f r) (g : valid f r) :
    accepted f r i ↔ i≤count r ∧ Clean (sequence f r) i ∧ Clean (next (sequence f r) i) (count r-i) :=
  (h.boundary i).trans (h.clean g).boundary

def token (i j : Nat) := Value.record [.word i.toUInt64,.word j.toUInt64]
@[simp] theorem token_eq (r : Input) : value r (Plan.token i j)=token (index r i) (index r j) := by
  simp [Plan.token,token,index]
theorem present (f : Form) (r : Input) (i) : Question.test r (Plan.has f i)=decide (index r i<total f r) := by
  cases f
  · change decide (index r i+1≤Plan.raw.len r) = decide (index r i<Plan.raw.len r)
    rfl
  all_goals exact Laws.isSome (s:=Plan.bytes) _ rfl
theorem fetched (f : Form) (r : Input) (i) : evaluate r (Plan.fetch f i)=(bytes f r (index r i)).toUInt64 := by
  cases f
  · exact Bytes.load_byte ..
  all_goals
    change (evaluate r (Collection.Octets.resident Plan.bytes i)).toUInt8.toUInt64 =
      (Collection.Octets.at_ (Plan.bytes.view r) (index r i)).toUInt64
    simp
theorem mask (f : Form) (r : Input) (i) :
    Question.test r (.cmp .eq (.bin .band (Plan.fetch f i) 192) 128) =
      decide (continuation (bytes f r (index r i)).toNat) := by
  change ((evaluate r (Plan.fetch f i) &&& 192) == 128) = _
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,fetched,Window.mark]
end Views

end Vive.Core.Reference.Library.UTF8
