-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Instances.Witness.Decision
import ViveProofs.Packages.WorkerLookup

/-! On a selected worker graph, direct binding makes the name
    exclusion set precise for every typed call. -/
namespace ViveProofs.Packages.Instances.Witness
open Vive.Core

variable {p : Checked} {policy : CallPolicy} {r : CallRestrictions} {i : ProcInstance}

private theorem direct (plain : p.methods = []) (i : ProcInstance) : destination p i = i := by
  simp [destination,plain,MethodTable.select,pure,Except.pure,Except.toOption]

private theorem effect (plain : p.methods = []) (issued : p.callRestrictions [] policy = .ok r)
    (excluded : policy.Excludes p i.name) : r.callEffect i.name i.types = .excluded := by
  obtain ⟨_,_,_,_,_,_,_,_,profile⟩ := Checked.restrictions_graph issued
  simp [CallPolicy.openEffects,plain,Except.pure,pure] at profile
  have hit := (contains_iff issued i).mpr (by simpa using excluded)
  simp [CallRestrictions.callEffect,Id.run,←profile,hit]

private theorem trace_name (plain : p.methods = []) (index : WorkerLookup.Exact p)
    (issued : p.callRestrictions [] policy = .ok r) (denied : policy.Excludes p n)
    (path : Path p r policy root req ps) (here : req.name = n) : ∃ d names why, Located p r policy root d names why := by
  have atName (q : CheckedProc) (mem : q ∈ p.procs) (i : ProcInstance) (eq : i.name = q.decl.name) :
      p.findProc? (destination p i).name = some q := by
    rw [direct plain,eq]
    exact index q mem
  induction denied generalizing req ps with
  | violation member invalid =>
    obtain ⟨issue,why⟩ := tested issued member
    cases issue with
    | none => exact (invalid ((CallPolicy.local_iff (Checked.restrictions_graph issued).2.1 why).mpr rfl)).elim
    | some => exact arrived path (atName _ member _ here) why
  | @caller q callee types member site denied ih =>
    obtain ⟨issue,why⟩ := tested issued member
    have body := atName q member req here
    cases issue with
    | some => exact arrived path body why
    | none =>
      let child := ProcInstance.ofCall callee types (q.decl.params.zip (destination p req).types)
      have use : Requested p (destination p req) child := ⟨q,body,callee,types,site,rfl⟩
      exact ih (.next path body why use (effect (i := child) plain issued denied)) rfl
  | unbound missing => simp [CallPolicy.Methods.Missing,plain] at missing
  | dispatch registered => simp [CallPolicy.Methods.Dispatch,plain] at registered

theorem named (plain : p.methods = []) (index : WorkerLookup.Exact p)
    (selected : Workers p [root]) (issued : p.callRestrictions [] policy = .ok r)
    (denied : policy.Excludes p root.name) :
    ∃ d ps why, r.witness p policy root = .ok (some (d,ps,why)) ∧ Located p r policy root d ps why := by
  obtain ⟨pool,ran,_⟩ := selected
  have closure := covers ran
  have start : destination p root ∈ pool := by rw [direct plain]; exact closure.roots _ (by simp)
  rcases complete (inspectable closure issued) start with found | ⟨_,absent⟩
  · exact found
  obtain ⟨d,names,why,loc⟩ := trace_name plain index issued denied (Walk.root (root := root)) rfl
  exact (absent d names why loc).elim

theorem Located.lookup (loc : Located p r policy root d ps why) : (p.findProc? d.name).map (·.decl) = some d := by
  obtain ⟨_,_,q,_,body,rfl,_⟩ := loc
  rw [(findDecl?_member body).2,body]
  rfl

end ViveProofs.Packages.Instances.Witness
