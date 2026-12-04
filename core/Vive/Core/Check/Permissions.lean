-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Requirements
import Vive.Core.Check.Nominals
import Vive.Core.Check.Contract

/-! The optional forget permission attached to a local slot comes
    from the same declaration lookup as the final checked program. -/
namespace Vive.Core

theorem Check.SameLookup.uses {rs ts : List Record} (h : SameLookup rs ts) (t : Ty) (k : ValueUse) :
    t.useParams rs k = t.useParams ts k := by
  have same (s) : rs.find? (·.name == s) = ts.find? (·.name == s) := by
    simpa only [findDecl?_eq] using congrFun h s
  unfold Ty.useParams
  split
  · congr 1
    funext u
    cases u <;> simp only [ThreadAccess.step,same]
  · simp only [same]

namespace Admission

def Retains (rs : List Record) (s : Slot) := s.derivedForget.isSome → Requirements.Valid rs .forget s.ty

/-- A local slot stores precisely the structural permission for
    its resolved type. Scalars use the built-in classification. -/
def Normalized (rs : List Record) (s : Slot) := s.derivedForget = (s.resolveUses rs).derivedForget

theorem Normalized.retains (h : Normalized rs s) : Retains rs s := by
  unfold Retains
  rw [h,Slot.resolveUses]
  split <;> intro known <;> first | exact known | contradiction

theorem Normalized.forget (h : Normalized rs s) (can : s.canForget) : Requirements.Valid rs .forget s.ty := by
  rcases Bool.or_eq_true_iff.mp can with derived | ordinary
  · exact h.retains derived
  exact Requirements.Valid.forget_extend ordinary

theorem Normalized.forgettable (h : Normalized rs s) (can : s.canForget) : Typing.forgettable s := by
  have allowed : (s.ty.useParams rs .forget).isSome := h.forget can
  unfold Typing.forgettable
  rw [h,Slot.resolveUses]
  cases ty : s.ty <;> rw [ty] at allowed <;> first | contradiction | rfl | simp [ty,allowed]

theorem Normalized.reorder (h : Check.SameLookup rs ts) (r : Normalized rs s) : Normalized ts s := by
  simpa only [Normalized,Slot.resolveUses,h.uses] using r

theorem Retains.reorder (h : Check.SameLookup rs ts) (r : Retains rs s) : Retains ts s := by
  intro present
  change (s.ty.useParams ts .forget).isSome = true
  rw [←h.uses]
  exact r present

private theorem normalized_unpool (s : Slot) : Normalized rs (unpool s) = Normalized rs s := by
  unfold unpool
  split <;> rfl

private theorem before (d : Proc) :
    (∀ s ∈ (beforePromising d).slots, Normalized rs s) ↔ ∀ s ∈ d.slots, Normalized rs s := by
  simp only [beforePromising,Proc.slots,List.forall_mem_append,List.forall_mem_map,normalized_unpool]

private theorem local_frame {d : Proc} (body_ : d.nativeLeaf = none ∧ d.isMethod = false)
    (h : contract d = declaredContract rs e) (stored : d.locals = declaredLocals rs e) :
    ∀ s ∈ d.slots, Normalized rs s := by
  by_cases ext : e.nativeLeaf.isSome || e.isMethod
  · simp only [declaredContract,ext,if_true] at h
    have leaf := congrArg Proc.nativeLeaf h
    have method := congrArg Proc.isMethod h
    change d.nativeLeaf = e.nativeLeaf at leaf
    change d.isMethod = e.isMethod at method
    simp [←leaf,←method,body_.1,body_.2] at ext
  simp only [declaredContract,declaredLocals,if_neg ext] at h stored
  have args : d.args = e.args.map (Slot.resolveUses rs) := congrArg Proc.args h
  simp only [Proc.slots,args,stored,List.forall_mem_append,List.forall_mem_map]
  exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem Origin.Produces.excluded {o : Origin} (ok : o.Produces p c seen checked) (h : q ∈ checked.procs) :
    q.excludesExplicitFault = seen.contains q.decl.name := by
  obtain ⟨raw,m,same⟩ := ok.raw_member h
  obtain ⟨_,_,b,_,read_⟩ := ok.procedure m
  have rel := (Bodies.inspection read_).1
  obtain ⟨_,e,read_⟩ := Result.bind_ok read_
  cases Except.ok.inj e
  obtain ⟨_,_,out⟩ := Result.bind_ok read_
  have leaf := congrArg CheckedProc.excludesExplicitFault same.symm
  have name := congrArg (fun x : CheckedProc => x.decl.name) same.symm
  change q.excludesExplicitFault = raw.excludesExplicitFault at leaf
  change q.decl.name = raw.decl.name at name
  rw [leaf,name,rel,←Except.ok.inj out]

theorem Origin.Produces.normalized {o : Origin} (ok : o.Produces p c seen checked) (member : q ∈ checked.procs) (body_ : q.LocalBody) :
    ∀ s ∈ q.decl.slots, Normalized checked.records s := by
  obtain ⟨_,_,b,hit,f⟩ := ok.frame member
  obtain ⟨initial,_,_,_,_,args,locals⟩ := resolveBody_issued hit
  have keep : frameContract (o.candidate b).decl = frameContract b.decl := Body.elaborate_frame b
  have prop : (o.candidate b).decl.nativeLeaf = none ∧ (o.candidate b).decl.isMethod = false := by
    have leaf := congrArg Proc.nativeLeaf f.decl
    have method := congrArg Proc.isMethod f.decl
    exact ⟨leaf.symm.trans body_.1,method.symm.trans body_.2⟩
  have raw := local_frame prop ((projected keep).trans args) ((storage keep).trans locals)
  have normalized := (before (o.candidate b).decl).mpr raw
  rw [←f.decl] at normalized
  have lookup := Check.declaration_lookup ok.declarations
  have eq : checked.records = o.raw.records := by rw [ok.image,Methods.inherit_records,ByteLiterals.intern_records]
  rw [eq]
  exact fun s has => Normalized.reorder lookup ((before q.decl).mp normalized s has)

theorem Origin.Produces.retains {o : Origin} (ok : o.Produces p c seen checked) (member : q ∈ checked.procs) (body_ : q.LocalBody) :
    ∀ s ∈ q.decl.slots, Retains checked.records s := fun s mem => (ok.normalized member body_ s mem).retains
end Admission
namespace Requirements
open Typing

/-- The normalization of a local body's slots is automatic. External
    declarations supply their slot metadata and callbacks at the boundary. -/
structure External (p : Checked) : Prop where
  foreign : ∀ q ∈ p.procs, ¬q.LocalBody → ∀ s ∈ q.decl.slots, Admission.Retains p.records s
  transport : ∀ q ∈ p.procs, (q.decl.foreignMode == .transport) → q.decl.locals = []
  callback : Callbacks p

theorem External.local_ (body_ : ∀ q ∈ p.procs, q.LocalBody ∧ q.decl.callback = none ∧ (q.decl.foreignMode == .transport) = false) :
    External p := by
  refine ⟨fun q h ext => (ext (body_ q h).1).elim,fun q h mode => ?_,fun q h callback => ?_⟩
  · rw [(body_ q h).2.2] at mode
    contradiction
  rw [(body_ q h).2.1] at callback
  contradiction

theorem External.headers (inputs : External p) (src : Admission.Origin.Produces o raw concrete excluded p) :
    ∀ q ∈ p.procs, Header p.records q := by
  intro q mem
  refine ⟨?_,inputs.transport q mem⟩
  by_cases h : q.LocalBody
  · exact src.retains mem h
  exact inputs.foreign q mem h

/-- Fault names reported by the source compiler suffice for the active
    table. Every subset admits the corresponding structural obligations. -/
structure Supplied (p : Checked) (n : Notes) (names : List String) : Prop where
  result : p.faultingProcs = .ok names
  policy : Faults.Policy p n (.ofList names)
  authorizes : ∀ s : Faults.Set, (∀ x ∈ s, x ∈ Std.HashSet.ofList names) →
    Contracts.Authorizes p.records (Contracts.roots p {n with faulty := s} declaredUses Typing.needs)

theorem Inference.supplied (r : Inference p [] seeds table) (plain : p.methods = []) (vis : Visits p n)
    (cb : Callbacks p) (visible : VisibleFaults p n)
    (growth : Nominals.Admitted p.records) (hdr : ∀ q ∈ p.procs, Header p.records q) :
    Supplied p n r.faults.names := by
  obtain ⟨read_,orig⟩ := r.report
  refine ⟨read_,named_policy read_ vis cb visible,fun s h => ?_⟩
  rw [←orig] at h
  exact r.authorizes_needs growth hdr vis (r.settled plain h)

theorem Supplied.least (h : Supplied p n names) (selected : Faults.collect p n = .ok n.faulty) :
    Faults.Policy p n n.faulty ∧ Contracts.Authorizes p.records (Contracts.roots p n declaredUses Typing.needs) := by
  obtain ⟨valid,subset⟩ := Faults.collected selected
  exact ⟨valid,h.authorizes n.faulty (subset _ h.policy)⟩

end Requirements

theorem check_visible_faults (ok : check raw = .ok p) (n) : Requirements.VisibleFaults p n := by
  obtain ⟨o,src⟩ := check_bodies ok
  exact fun _ h _ _ _ => (src.excluded h).trans (by simp)

theorem check_supplied (ok : check raw = .ok p) (plain : Admission.Ordinary p)
    (active : Requirements.needsInference p) (ext : Requirements.External p) (vis : Requirements.Visits p n) :
    ∃ names, Requirements.Supplied p n names := by
  obtain ⟨o,src⟩ := check_bodies ok
  obtain ⟨_,⟨r⟩⟩ := check_inference ok plain active
  exact ⟨_,r.supplied plain.1 vis ext.callback (check_visible_faults ok n) (check_nominals ok) (ext.headers src)⟩

theorem KeyLower.ConcreteImage.recheck_supplied {im : KeyLower.ConcreteImage} (ok : im.recheck = .ok p)
    (plain : Admission.Ordinary p) (active : Requirements.needsInference p) (ext : Requirements.External p)
    (vis : Requirements.Visits p n) (visible : Requirements.VisibleFaults p n) :
    ∃ names, Requirements.Supplied p n names := by
  obtain ⟨o,src⟩ := im.recheck_bodies ok
  obtain ⟨_,⟨r⟩⟩ := im.recheck_inference ok plain active
  exact ⟨_,r.supplied plain.1 vis ext.callback visible (im.recheck_nominals ok) (ext.headers src)⟩

end Vive.Core
