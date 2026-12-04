-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Reader

/-! A mathematical model can exclude instruction paths which would
    require an invalid input. A complete output frame on every
    model input proves that the selected cases cover its domain. -/
namespace Vive.Core.Reference.Library.Collection

namespace Reachable
open Adapter (Diagram)
def impossible := refuse []
def consistent {c : Contract} (b : Branch c) := ∀ t ∈ b.val.tests, (t.1,!t.2) ∉ b.val.tests
instance {c : Contract} (b : Branch c) : Decidable (consistent b) := by unfold consistent; infer_instance
theorem coherent {c : Contract} (r : Input) : consistent (classify c r) := by
  rintro ⟨q,b⟩ pos neg
  have h : Question.test r q=b := Diagram.test (a:=classify c r) rfl pos
  have h' : Question.test r q=(!b) := Diagram.test (a:=classify c r) rfl neg
  cases b <;> simp_all
def admitted (c : Contract) (b : Branch c) := b.out.fields.length=c.input.length ∧ consistent b
instance (c b) : Decidable (admitted c b) := by unfold admitted; infer_instance
def choices (c : Contract) := c.result.leaves.attach.filter (fun b => decide (admitted c b))
abbrev Choice (c : Contract) := {b : Branch c // b ∈ choices c}
abbrev Domain (c : Contract) := {x : Input // classify c x ∈ choices c}
def outcome (c : Contract) (x : Domain c) := c.spec x.val
def family (c : Contract) (p : Checked) : Adapter.Family (outcome c) (Choice c) Scalar Term p where
  all := (choices c).attach
  covers := by intro k; simp
  input b := Given b.val
  request b x := ⟨x.val,by rw [x.property]; exact b.property⟩
  complete x := ⟨⟨classify c x.val,x.property⟩,⟨x.val,rfl⟩,rfl⟩
  world b := world b.val
  pattern b := c.pattern b.val.out
  meaning _ x := meaning x
  reader b := reader p b.val
def full (v : Adapter.Call) := v.out.size=v.args.size
def point (c : Contract) (r : Input) (ok : full (c.spec r)) : Domain c := ⟨r,by
  simp only [full,Contract.spec,interpret,List.size_toArray,List.length_map] at ok
  simp [choices,admitted,classify,Diagram.outcome]
  exact ⟨ok,coherent r⟩⟩
def certifyTrips? (trips : Nat) (c : Contract) (encode : I → Input) (spec : I → Adapter.Call)
    (h : ∀ x,c.spec (encode x)=spec x) (width : ∀ x, full (spec x)) (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation spec p q) := do
  let f := family c p
  let checked ← {f with reader:=fun b => {(f.reader b) with trips}}.certify? q
  return ⟨checked.cost,fun x => by
    rw [←h]
    exact checked.executes (point c (encode x) (by rw [h]; exact width x))⟩
abbrev certify? {I : Type} := certifyTrips? (I:=I) 0
end Reachable

end Vive.Core.Reference.Library.Collection
