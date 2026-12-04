-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases
import ViveProofs.Libraries.IndexedSort.Execution

/-! Every functional contract establishes a finite Reference return.
    A counted contract additionally supplies an explicit linear
    instruction budget. A postcondition may characterize returned
    values by a relation such as ordering and permutation. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

open Reference Reference.Library
structure Requirement where
  args : Slots
  initial : Memory
  policy : RunPolicy
  post : IndexedSort.Post
def Requirement.ofCall (x : Adapter.Call) : Requirement :=
  ⟨x.args,x.initial,x.policy,fun ok slots final => ok=x.ok ∧ slots=x.out ∧ final=x.final⟩
def Requirement.run (x : Requirement) (p : Checked) (q : CheckedProc) :=
  IndexedSort.Produces p x.policy (Machine.frame q x.args) x.initial x.post
theorem Requirement.exact (x : Adapter.Call) :
    (ofCall x).run p q ↔ ∃ n,x.runs p q n := by
  constructor
  · rintro ⟨n,_,_,_,h,rfl,rfl,rfl⟩; exact ⟨n,h⟩
  · rintro ⟨n,h⟩; exact ⟨n,_,_,_,h,rfl,rfl,rfl⟩

inductive Guarantee where
  | counted
  | postcondition
  deriving DecidableEq
namespace Guarantee
variable {I : Type} {p : Checked} {q : CheckedProc}
abbrev Statement : Guarantee → Type
  | .counted => Adapter.Call | .postcondition => Requirement
abbrev Proof : (k : Guarantee) → (I → k.Statement) → Checked → CheckedProc → Type
  | .counted,s,p,q => Adapter.Implementation s p q
  | .postcondition,s,p,q => PLift (∀ x,Requirement.run (s x) p q)
def cost? : (k : Guarantee) → {s : I → k.Statement} → k.Proof s p q → Option Adapter.Cost
  | .counted,_,e => some e.cost | .postcondition,_,_ => none
def expectation : (k : Guarantee) → k.Statement → Requirement
  | .counted,x => Requirement.ofCall x | .postcondition,x => x
abbrev runs : (k : Guarantee) → {s : I → k.Statement} → k.Proof s p q → k.Statement → Prop
  | .counted,_,e,x => Adapter.Call.runs x p q (e.cost.bound x.units)
  | .postcondition,_,_,x => Requirement.run x p q
theorem executed (k : Guarantee) {s : I → k.Statement} (e : k.Proof s p q) (x : I) : k.runs e (s x) := by
  cases k
  · exact e.executes x
  · exact e.down x
theorem observes (k : Guarantee) {s : I → k.Statement} (e : k.Proof s p q) (x : I) :
    (k.expectation (s x)).run p q := by
  cases k
  · exact (Requirement.exact _).mpr ⟨_,e.executes x⟩
  · exact e.down x
end Guarantee

end ViveProofs.Libraries.Authored
