-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Reselection.Authority
import ViveProofs.Packages.Resolution.Winner

/-! Source reuse retains exactly the feasible call edges of the
    caller, including the callback of a native leaf. Method authority
    establishes that a monomorphic callback keeps its target. -/
namespace ViveProofs.Packages.Reselection
open Vive.Core KeyLower
open Instances (concrete Needed Requested Edge)

variable {p g : Checked} (keep : p.specializeRoots roots imageLayout = .ok (g,[])) (plain : Resolution.Concrete p)

private theorem no_dispatch (req : ProcInstance) (missing : p.methods.lookup req.name = none) :
    p.selectMethod req = .ok req := by
  simp [Checked.selectMethod,MethodTable.select,Checked.checkMethodBounds,missing,pure,Except.pure,bind,Except.bind]

include keep plain in
/-- Every call made by a retained worker has zero type arguments and
    resolves to its literal target name. -/
theorem call (here : Needed p (roots.map concrete) (concrete n))
    (member : p.procedure n = .ok q) (invokes : q.Invokes k ts) :
    ts = [] ∧ p.selectMethod (concrete k) = .ok (concrete k) ∧ Edge p (concrete n) (concrete k) := by
  let req := ProcInstance.ofCall k ts (q.decl.params.zip [])
  have requested : Requested p (concrete n) req := ⟨q,Instances.procedure_iff.mp member,k,ts,invokes,rfl⟩
  have h := Instances.native keep
  have available := h.resolved.resolved _ ((h.needed _).mpr here)
  obtain ⟨dest,found⟩ := available.2 _ requested
  obtain ⟨_,source,hit,ok,_⟩ := ready keep here
  have eq : source = q := Except.ok.inj (hit.symm.trans member)
  subst source
  have empty : ts = [] := by
    rcases invokes with ⟨_,_,_,_,_,_,_,call⟩ | ⟨_,callback⟩
    · have choose := no_dispatch req (reusable_call ok call)
      have same := (ready keep (.call here ⟨_,requested,choose⟩)).1
      simpa [req,ProcInstance.ofCall] using same
    · simp only [reusableBody,Bool.and_eq_true,callback,Option.all_some,List.isEmpty_iff] at ok
      exact ok.1.1.1.2
  subst ts
  change p.selectMethod (concrete k) = .ok dest at found
  cases plain _ _ found
  exact ⟨rfl,found,req,requested,found⟩

include keep plain in
theorem edge (here : Needed p (roots.map concrete) (concrete n)) :
    Edge p (concrete n) target ↔ target.types = [] ∧ Environment.Calls g n target.name := by
  constructor
  · rintro ⟨_,⟨q,get_,k,ts,inv,rfl⟩,pick⟩
    have found := Instances.procedure_iff.mpr get_
    obtain ⟨rfl,expected,_⟩ := call keep plain here found inv
    change p.selectMethod (concrete k) = .ok target at pick
    cases Except.ok.inj (pick.symm.trans expected)
    have name : q.decl.name = n := Instances.procedure_name found
    have member : q ∈ g.procs := (original keep).mpr (by rw [name]; exact ⟨here,found⟩)
    have possible := (sourceGraphWith_results (search keep)).2.2.2 _ member
    have sites : q.callSites.isOk := by
      unfold CheckedProc.allReachable at possible
      unfold CheckedProc.callSites
      cases view : q.bodyFlow
      · rw [view] at possible; cases possible.2
      · rfl
    exact ⟨rfl,q,member,name,sites,[],inv⟩
  · obtain ⟨k,ts⟩ := target
    rintro ⟨rfl,q,m,rfl,_,_,inv⟩
    exact (call keep plain here ((original keep).mp m).2 inv).2.2

include keep in
theorem known (req : Needed p (roots.map concrete) i) :
    i.types = [] ∧ ∃ q ∈ g.procs, p.procedure i.name = .ok q ∧ q.decl.name = i.name := by
  obtain ⟨empty,q,member,_⟩ := ready keep req
  have name := Instances.procedure_name member
  have got : concrete q.decl.name = i := by cases i; simp_all [concrete]
  exact ⟨empty,q,(original keep).mpr ⟨got ▸ req,name ▸ member⟩,member,name⟩

include keep plain in
theorem calls_closed (src : Environment.Calls g n k) : Needed p (roots.map concrete) (concrete k) := by
  obtain ⟨q,m,rfl,_,_,hit⟩ := src
  obtain ⟨path,get_⟩ := (original keep).mp m
  exact .call path (call keep plain path get_ hit).2.2

end ViveProofs.Packages.Reselection
