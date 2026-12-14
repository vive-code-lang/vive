-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Registry

/-! Specialize the traversal of a unit to a named object allocation
profile. The projected plan retains the ordinary child order and
descriptor reset. Every storage release in the selected graph uses
the same element layout and guarded object endpoint. -/
namespace Vive.C.Resources.Aligned

def Endpoint.traversal (e : Endpoint) : Action :=
  match e.receiver with
  | .cell => .cell e.visit
  | .store k => .store k.kind e.visit

def project (p : Profile) : Action → Option Action
  | .object e => if e.profile = p then some e.traversal else none
  | .store .. | .cell .. | .walk .. => none
  | op => some op

def select (r : Registry) (p : Profile) : Registry :=
  {r with functions := r.functions.filterMap fun (f,k) => do
    return ({f with body := ← f.body.mapM (project p)},k)}

def profiles (r : Registry) : List Profile :=
  (r.functions.filterMap fun (f,_) =>
    match f.body with | [.object op] => some op.profile | _ => none).eraseDups

mutual
def Profile.fits (p : Profile) : Shape → Bool
  | .link .. => false
  | .word | .owner | .atom .. => true
  | .product xs | .fixed xs | .nullable _ _ xs | .tagged xs => p.fields xs
  | .array _ s | .arrayPrefix _ s => p.fits s
  | .cell name _ s => p.container == .buffer && name == p.element && p.fits s
  | .store kind name _ s => p.container.kind == kind && name == p.element && p.fits s

def Profile.fields (p : Profile) : Shapes → Bool
  | .nil => true
  | .cons x xs => p.fits x && p.fields xs
end

theorem selected (hit : (f,k) ∈ (select r p).functions) :
    ∃ original, (original,k) ∈ r.functions ∧
      f = {original with body := f.body} ∧ original.body.mapM (project p) = some f.body := by
  obtain ⟨⟨original,_⟩,found,raw⟩ := List.mem_filterMap.mp hit
  obtain ⟨_,body,result⟩ := Option.bind_eq_some.mp raw
  cases Option.some.inj result
  exact ⟨original,found,rfl,body⟩

def storageAction (op : Action) := op matches .store .. | .cell ..

theorem object (h : project p op = some resulting)
    (resource : storageAction resulting) :
    ∃ endpoint, op = .object endpoint ∧ endpoint.profile = p ∧ resulting = endpoint.traversal := by
  cases op <;> simp [project] at h <;> try {subst resulting; contradiction}
  exact ⟨_,rfl,h.1,h.2.symm⟩

end Vive.C.Resources.Aligned
