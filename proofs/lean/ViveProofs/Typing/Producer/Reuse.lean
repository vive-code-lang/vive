-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Inventory
import ViveProofs.Typing.Producer.Selection

/-! Lexical reuse preserves every visited procedure intact. The
    worker inventory is closed under each direct call since every
    instruction was reachable and methods were excluded. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing KeyLower
open Packages.Instances (Workers)

private def Kept (p g : Checked) := ∀ b ∈ g.procs, p.findProc? b.decl.name = some b

private theorem Kept.lookup (h : Kept p g) (mem : b ∈ g.procs) : g.findProc? b.decl.name = some b := by
  cases seen : g.findProc? b.decl.name
  · rw [Checked.findProc?_eq] at seen
    have missing := List.find?_eq_none.mp seen _ mem
    simp at missing
  obtain ⟨other,name⟩ := findDecl?_member seen
  have same := h _ other
  rw [name,h _ mem] at same
  exact same.symm

private theorem method_absent (ok : reusableBody p b) (site : Mentions b.code n) : p.methods.lookup n = none := by
  obtain ⟨pc,ts,args,ws,y,no,hit⟩ := site
  obtain ⟨hi,found⟩ := Array.getElem?_eq_some_iff.mp hit
  simp only [reusableBody,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have missing := Array.any_eq_false.mp ok.2 pc hi
  rw [found] at missing
  cases h : p.methods.lookup n <;> simp only [keyOperand?,h,Option.isSome_none,Option.isSome_some,Bool.false_or] at missing <;> first | rfl | contradiction

private theorem invoked (impl : body b) (all_ : b.allReachable = .ok true) (site : Mentions b.code n) :
    ∃ ts, b.Invokes n ts := by
  have local_ : b.LocalBody := by simpa [body,CheckedProc.LocalBody] using impl
  obtain ⟨_,entire⟩ := ((CheckedProc.allReachable_iff _).mp all_).resolve_right fun not_ => not_.1 local_
  obtain ⟨pc,ts,args,ws,y,no,hit⟩ := site
  exact ⟨ts,.inl ⟨local_,pc,_,_,_,_,(entire pc).mpr (Array.getElem?_eq_some_iff.mp hit).1,hit⟩⟩

theorem retained_call {p : Checked} (workers : Workers p roots) (lookup : p.findProc? b.decl.name = some b)
    (called : b.Invokes n ts) (plain : p.methods.lookup n = none) : ∃ d, p.findProc? n = some d := by
  obtain ⟨used,ran,names⟩ := workers
  have cover := Packages.Instances.covers ran
  have mem : b.decl.name ∈ used.map ProcInstance.name := names ▸ List.mem_map.mpr ⟨b,(findDecl?_member lookup).1,rfl⟩
  obtain ⟨i,hi,name⟩ := List.mem_map.mp mem
  let req := ProcInstance.ofCall n ts (b.decl.params.zip i.types)
  have actual : Packages.Instances.Requested p i req := ⟨b,name ▸ lookup,n,ts,called,rfl⟩
  have ready : req ∈ used := by
    refine cover.closed i hi req ⟨req,actual,?_⟩
    have absent : p.methods.lookup req.name = none := plain
    simp [Checked.selectMethod,MethodTable.select,Checked.checkMethodBounds,absent,pure,bind,Except.bind,Except.pure]
  obtain ⟨d,hit,_⟩ := (cover.resolved _ ready).1
  exact ⟨d,hit⟩

theorem reused_source (published : Published p) (ran : sourceGraph? p all = .ok (some graph))
    (workers : Workers graph roots) (mem : b ∈ graph.procs) (impl : body b) : WorkerSource graph b := by
  obtain ⟨unchanged,mapped,_,old⟩ := sourceGraphWith_results ran
  have method : graph.methods = p.methods := by rw [unchanged]
  have kept : Kept p graph := by
    intro v hit
    obtain ⟨i,_,found⟩ := Result.mapM_produced mapped hit
    rw [Packages.Instances.procedure_name found]
    change p.procedure i.name = .ok v at found
    cases eq : p.findProc? i.name <;> simp only [Checked.procedure,eq,Option.elim] at found <;> cases found
    rfl
  have selected : Selection p graph (fun _ => True) :=
    ⟨by rw [unchanged],method,fun d h _ => ⟨d,kept d h,rfl⟩⟩
  refine selected.source published mem impl ⟨trivial,fun n site => ?_⟩
  obtain ⟨ok,entire⟩ := old b mem
  obtain ⟨ts,inv⟩ := invoked impl entire site
  have noMethod : graph.methods.lookup n = none := method ▸ method_absent ok site
  obtain ⟨d,hit⟩ := retained_call workers (kept.lookup mem) inv noMethod
  exact ⟨noMethod,d,Option.mem_toList.mpr hit,trivial⟩

theorem reused_inferred (published : Published p) (ran : sourceGraph? p all = .ok (some graph))
    (workers : Workers graph roots) (mem : b ∈ graph.procs) (impl : body b) (form : FormedBody graph b) :
    Inferred (env graph b.decl plan) b := (reused_source published ran workers mem impl).inferred form

end ViveProofs.Typing.Producer
