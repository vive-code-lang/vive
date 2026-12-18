-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Loans
import ViveProofs.Packages.Resolution.Authorizations
import ViveProofs.Packages.Retained.Headers
import Vive.Core.Check.Declared.Producer

/-! The declared loan targets and call arguments of an admitted template
    meet the storage model's substitution rules at authorized instances. -/
namespace ViveProofs.Packages.Loans
open Vive.Core

private theorem scalar {t : Ty} (value : Typing.Formed (findDecl? rs Record.name) [] false t)
    (checked : (Requirements.Property.integer.parameters rs t).isSome ∨
      (Requirements.Property.floating.parameters rs t).isSome) : t.isScalar := by
  cases t <;> try rfl
  case var => cases value; contradiction
  all_goals simp [Requirements.Property.parameters,Requirements.Property.step,Ty.collectParams,Ty.intDomain?] at checked

/-- Source instance authorization establishes the arity and scalar storage
    of every supplied numeric argument. -/
theorem Substitution.ofAuthorized {p : Checked} {q : CheckedProc} {inst : ProcInstance}
    (checked : Vive.Core.check source_ = .ok p) (known : p.findProc? inst.name = some q)
    (auth : Resolution.Authorized p inst q)
    (value : Typing.Formed (findDecl? p.records Record.name) q.decl.params false ty) :
    Substitution p.records q.decl inst.types ty := by
  obtain ⟨_,found,count⟩ := auth.applied.1
  cases Option.some.inj (found.symm.trans known)
  refine Substitution.ofChecked checked value count ?_
  intro n h
  simp only [ScalarInputs.scalarType,Bool.and_eq_true,List.any_eq_true,List.contains_iff_mem] at h
  obtain ⟨⟨⟨kind,name⟩,declared,test⟩,inParams⟩ := h
  simp only [Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨num,rfl⟩ := test
  obtain ⟨t,hit,formed⟩ := auth.applied.binds known name inParams
  have args : (Ty.var name).subst (q.decl.params.zip inst.types) = t := by simp [Ty.subst,hit]
  rw [args]
  apply scalar formed
  have member : (Requirements.propertyOf kind,name) ∈ Requirements.bounds q.decl :=
    List.mem_map.mpr ⟨(kind,name),declared,rfl⟩
  have check_ := Result.forM_ok auth.bounds member
  simp [Requirements.Property.check,args] at check_
  split at check_ <;> try contradiction
  rename_i certified
  cases kind <;> first | contradiction | exact Or.inl certified | exact Or.inr certified

theorem Borrows.formed {p : Checked} (loan : Borrows q i ty)
    (signature : Typing.Signature (Typing.env p q.decl plan)) :
    Typing.Formed (findDecl? p.records Record.name) q.decl.params false ty := by
  obtain ⟨_,nonground,src,dst,target,op,yes,no,_,_,_,slot,kind,_⟩ := loan
  let g := Typing.env p q.decl plan
  have bound : dst < g.slots.size := by
    change dst < q.decl.slots.toArray.size
    simpa using (List.getElem?_eq_some_iff.mp slot).1
  have form := (signature.declared bound).1
  change Typing.SlotType p.records q.decl.params (q.decl.slots.toArray[dst]?.getD default).ty at form
  rw [List.getElem?_toArray,slot,Option.getD_some] at form
  rcases kind with kind | kind <;> rw [kind] at form
  · exact form
  · cases ty <;> try exact form
    simp [TypeGrowth.isGround,Ty.anyTerm,Ty.inner?] at nonground

/-- At any authorized instance, a written call carries the conditions
    to the named callee on the substituted tuple. -/
theorem Path.typedCall {p : Checked} {q : CheckedProc} {inst : ProcInstance}
    (path : Path p root actual (q.decl.name,i) inst.types)
    (checked : Vive.Core.check source_ = .ok p) (known : p.findProc? inst.name = some q)
    (auth : Resolution.Authorized p inst q) (sent : Written q i dest ts) :
    let next := ts.map (·.subst (q.decl.params.zip inst.types))
    ∃ target, p.findProc? dest.1 = some target ∧ next.length = target.decl.params.length ∧
      Path p root actual dest next := by
  have member := (findDecl?_member known).1
  obtain ⟨xs,ws,y,z,here,mode⟩ := sent
  obtain ⟨pc,slot⟩ := List.getElem?_of_mem here
  have hit : q.code[pc]? = some (.step (.call dest.1 ts xs ws) y z) := by simpa using slot
  obtain ⟨_,ok⟩ := check_bodies checked
  rcases (ViveProofs.Typing.Producer.produced_operator (plan := {}) ok member hit).resolved with h | bad
  · obtain ⟨d,callee,application⟩ := h.1
    change (p.findProc? dest.1).map (·.decl) = some d at callee
    obtain ⟨target,found,rfl⟩ := Option.map_eq_some'.mp callee
    exact ⟨target,found,by simpa using application.1,path.call member (.inl ⟨xs,ws,y,z,here,mode⟩) fun t ht =>
      Substitution.ofAuthorized checked known auth (application.2.2.1 t ht)⟩
  · contradiction

/-- A declared callback inherits the provider's type substitution. -/
theorem Path.typedCallback {p : Checked} {q : CheckedProc} {inst : ProcInstance}
    (path : Path p root actual (q.decl.name,none) inst.types)
    (checked : Vive.Core.check source_ = .ok p) (callbacks : Resolution.CallbackTypes p)
    (known : p.findProc? inst.name = some q) (auth : Resolution.Authorized p inst q)
    (cb : q.decl.callback = some (n,ts)) :
    Path p root actual (n,none) (ts.map (·.subst (q.decl.params.zip inst.types))) := by
  have member := (findDecl?_member known).1
  have types := callbacks q member (n,ts) (by simp [cb])
  exact path.call member (.inr ⟨rfl,rfl,cb⟩) fun t ht =>
    Substitution.ofAuthorized checked known auth (types t ht)

/-- Admission supplies the shared loan's declared target. Authorization
    checks the tuple used to instantiate that target. -/
theorem Path.typedSafe {p : Checked} {q : CheckedProc} {inst : ProcInstance}
    (path : Path p root actual (q.decl.name,some i) inst.types)
    (ok : Holds p actual root) (checked : Vive.Core.check source_ = .ok p)
    (known : p.findProc? inst.name = some q) (auth : Resolution.Authorized p inst q)
    (loan : Borrows q i ty) :
    Storage.ArenaFree p.records (ty.subst (q.decl.params.zip inst.types)) := by
  have member := (findDecl?_member known).1
  have form := loan.formed (check_signatures checked q member {})
  exact (path.safe ok member loan (Substitution.ofAuthorized checked known auth form)).1

/-- Publication may rewrite call targets. The retained worker still has
    its original slot types and sees the source instance's record layouts. -/
theorem Path.sourceSafe {p g : Checked} {q w : CheckedProc} {inst : ProcInstance}
    (path : Path g root actual (w.decl.name,some i) inst.types)
    (ok : Holds g actual root) (src : Vive.Compiler.fromFiles files = .ok p)
    (inputs : roots ⊆ Cost.Specialization.ordinary p) (run : p.instancesFrom roots = .ok all)
    (used : inst ∈ all) (known : p.findProc? inst.name = some q)
    (published : Vive.Compiler.Package.publicationGraph p = .ok g) (worker : g.findProc? inst.name = some w)
    (loan : Borrows w i ty) :
    Storage.ArenaFree g.records (ty.subst (w.decl.params.zip inst.types)) := by
  obtain ⟨_,_,_,_,_,_,checked⟩ := (Surface.admit_iff ..).mp src
  obtain ⟨_,found,same⟩ := Retained.keeps (check_unique checked) published _ _ known
  cases Option.some.inj (found.symm.trans worker)
  have records : g.records = p.records := by
    rcases Vive.Compiler.Package.publication_cases published with rfl | ⟨_,_,_,prepared⟩
    · rfl
    · exact AdmissionInstances.records prepared
  have sig := check_signatures checked q (findDecl?_member known).1 {}
  rw [←same] at sig
  have form := loan.formed sig
  rw [same] at form
  have auth := Resolution.from_files src inputs run used known
  have subst_ := Substitution.ofAuthorized checked known auth form
  rw [←same,←records] at subst_
  exact (path.safe ok (findDecl?_member worker).1 loan subst_).1

end ViveProofs.Packages.Loans
