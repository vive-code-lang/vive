-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Structural
import Vive.Core.Typing.Records

/-! A finite permission annotation can refer back to itself through
    recursively owned records. Each member must justify all its immediate
    children. This avoids any recursive unfolding of nominal declarations
    inside the verifier. -/
namespace Vive.Core.Typing

inductive Duty where
  | copy | forget | dispose | key | order | object | mobile | share | integer | floating
  deriving DecidableEq, Hashable, Inhabited

abbrev Permit := Duty × Ty
abbrev Permissions := Std.HashSet Permit

/-- The empty list justifies a leaf. An abstract parameter retains its
    corresponding specialization duty. Missing rules never justify a type. -/
def Duty.children (rs : List Record) (k : Duty) : Ty → Option (List Ty)
  | .var _ => some []
  | .named name args => do
    let r ← findDecl? rs Record.name name
    match k with
    | .integer | .floating => none
    | .dispose =>
      guard (!r.isResource)
      if r.isHostOwned then guard r.hostBinding.isSome; return []
    | .copy | .forget =>
      let use := if k == .copy then ValueUse.duplicate else .forget
      guard (r.derives.contains use && !r.isResource && !r.isHostOwned && !r.isScoped)
    | .key | .order =>
      guard r.cases.isEmpty
      if r.hasOrderProjection then
        guard (k == .order)
        return (r.orderFieldsAt args).map (·.ty)
      guard (!r.isResource && !r.isHostOwned)
    | .object => guard r.reprC
    | .mobile | .share =>
      let access := if k == .mobile then ThreadAccess.transfer else .share
      guard ((access.step rs (.named name args)).isSome)
    return (r.fieldsAt args).map (·.ty)
  | .array _ t => if k == .order || k == .key || k == .integer || k == .floating then none else some [t]
  | .cell t | .buf t | .slots t => if k == .dispose || k == .mobile || k == .share then some [t] else none
  | .compact t | .arrayPrefix _ t => if k == .dispose then some [t] else none
  | .destination t | .destinations t => if k == .mobile then some [t] else none
  | ty =>
    let allowed : Bool := match k with
      | .integer => ty.intDomain?.isSome
      | .floating => (ty matches .fp _)
      | .key | .order => ty.intDomain?.isSome || ty == .owner
      | .object | .share => ty.isScalar
      | .mobile => ty.isScalar || ty == .owner
      | .copy | .forget => ty.isScalar || ty.isHostBorrow
      | .dispose => ty.isBorrowed || ty.isScalar || ty == .owner
    if allowed then some [] else none

def Closed (rs : List Record) (used : Permissions) : Prop :=
  ∀ v ∈ used.toList, Found (v.1.children rs v.2) fun children => ∀ t ∈ children, (v.1,t) ∈ used

instance : Decidable (Closed rs used) := by unfold Closed; infer_instance

inductive Component (rs : List Record) (k : Duty) (root : Ty) : Ty → Prop
  | here : Component rs k root root
  | child : Component rs k root t → k.children rs t = some children → u ∈ children → Component rs k root u

/-- Even through cycles, no finite path from an authorized operation can
    reach a component forbidden by its structural rule. -/
theorem Closed.components (h : Closed rs used) (permitted : (k,root) ∈ used) (path : Component rs k root t) :
    (k,t) ∈ used ∧ ∃ children, k.children rs t = some children := by
  have mem : (k,t) ∈ used := by
    induction path with
    | here => exact permitted
    | child _ edge item ih =>
      obtain ⟨_,found,all⟩ := h _ (Std.HashSet.mem_toList.mpr ih)
      cases Option.some.inj (found.symm.trans edge)
      exact all _ item
  obtain ⟨_,hit,_⟩ := h _ (Std.HashSet.mem_toList.mpr mem)
  exact ⟨mem, _, hit⟩

end Vive.Core.Typing
