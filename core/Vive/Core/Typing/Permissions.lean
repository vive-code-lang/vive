-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Operands
import Vive.Core.Parallel.Site

/-! A finite permission annotation can refer back to itself through
    recursively owned records. Each member must justify all its immediate
    children. This avoids any recursive unfolding of nominal declarations
    inside the verifier. -/
namespace Vive.Core.Typing

inductive Duty where
  | copy | forget | dispose | key | order | object | mobile | share | integer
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
    | .integer => none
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
  | .array _ t => if k == .order || k == .key || k == .integer then none else some [t]
  | .cell t | .buf t | .slots t => if k == .dispose || k == .mobile || k == .share then some [t] else none
  | .compact t | .arrayPrefix _ t => if k == .dispose then some [t] else none
  | .destination t | .destinations t => if k == .mobile then some [t] else none
  | ty =>
    let allowed : Bool := match k with
      | .integer => ty.intDomain?.isSome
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

def declaredUses (g : Env) : List Permit := g.slots.toList.flatMap fun s =>
  (if s.derivedForget.isSome then [(.forget,s.ty)] else []) ++
    (match s.ty with
     | .view _ t => [(.object,t)]
     | .buf t => if g.caller.foreignMode == .transport then [(.mobile,t)] else []
     | _ => [])

/-- A shared reader needs permission for the representation it exposes.
    Destination views move each filled item to their arena. -/
def captureDuty (g : Env) (i : Nat) (formal : Slot) : Option Permit := Id.run do
  let s := g.slot i
  if let .ref (.destinations elem) := s.ty then return some (.mobile,elem)
  if s.live && (i < g.caller.args.length || s.byteSource.isSome) && (s.ty.isMemoryView || s.ty.isTypedView) then return none
  if formal.live && formal.origins.isNone then
    match s.ty with
    | .ref t | .slice t => return some (.share,t)
    | _ => pure ()
  return some (.mobile,s.ty)

def captures (g : Env) (q : CheckedProc) (pc : Nat) : List Permit := Id.run do
  let .ok site := Parallel.site q pc | return []
  return [site.left,site.right].flatMap fun arm =>
    let formals := (g.callee arm.name).map (·.args)
    (arm.slots.zip (formals.getD [])).filterMap fun (i,s) => captureDuty g i s

def usedBy (g : Env) : Op → List Permit
  | .scalar a (.copy _) | .scalar a (.project ..) | .object (.fill _ a _) => [(.copy,g.ty a)]
  | .call name ts .. =>
    (g.callee name).toList.flatMap fun q =>
      let t := fun n => (Ty.var n).subst (q.params.zip ts)
      q.keyParams.map (fun n => (.key,t n)) ++ q.orderParams.map (fun n => (.order,t n))
  | .clear a => [(.forget,g.ty a)]
  | .drop a => [(.dispose,g.ty a)]
  | .hash _ a | .equal a _ | .compareKeys _ a _ => [(.key,g.ty a)]
  | .hashRef _ a | .relateRefs .equal _ a _ => [(.key,(g.ty a).referent)]
  | .relateRefs .compare _ a _ => [(.order,(g.ty a).referent)]
  | .equalViews _ a _ => match g.ty a with | .slice t => [(.integer,t)] | _ => []
  | .copyWithin a .. | .copyFromSlice a .. =>
    match g.ty a with | .buf t => [(.copy,t),(.forget,t)] | _ => []
  | .extendWithin a .. | .appendSlice a .. =>
    match g.ty a with | .buf t => [(.copy,t)] | _ => []
  | _ => []

end Vive.Core.Typing
