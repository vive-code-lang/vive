-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Parallel.Site
import ViveProofs.CoreSyntax.Policy.Retarget
import Vive.Core.Check.ProcedureNames

/-! Public Core admission checks every joined call in the requirement
    graph. Method selection preserves the dispatch instruction, its
    edges and the original declaration carrying the worker grants. -/
namespace ViveProofs.CoreSyntax.Protocol.Parallel
open Vive.Core (Proc Checked CheckedProc)
open Vive.Core.IR (Grants GrantCut)
open Vive.Core.Parallel (Site)
open Vive.Core.Parallel.Grant
open Vive.Std (Library)
open Vive.Std.GrantSyntax (sideName)
open Vive.Std.Primitives (grantCut?)
open Vive.Core.Requirements (Inference hasWorkers needsInference)
open Vive.Core.AdmissionInstances (calls bindCalls dispatchFor nameInstances)
open Vive.Core.Admission (Safety Ordinary)
open Policy (Rebound worker_image)

def Gate (q : CheckedProc) (pc yes no : Nat) := q.code[pc]? = some (.step .joinStart yes no)

theorem enabled {p : Checked} (proc : q ∈ p.procs) (gate : Gate q pc yes no) : needsInference p := by
  obtain ⟨fit,same⟩ := Array.getElem?_eq_some_iff.mp gate
  have active : Vive.Core.Parallel.hasGate q := Array.any_eq_true.mpr ⟨pc,fit,by simp only [same]⟩
  have w : hasWorkers p := List.any_eq_true.mpr ⟨q,proc,by simp [active]⟩
  simp [needsInference,w]

theorem accepted (h : Vive.Core.Requirements.infer p instances seeds = .ok table) (proc : q ∈ p.procs)
    (gate : Gate q pc yes no) : Resolved p q pc := by
  obtain ⟨r⟩ := (Vive.Core.Requirements.inference_iff (enabled proc gate)).mp h
  exact checked r proc gate

theorem rebound (h : Rebound p q t) (gate : Gate q pc yes no) : Gate t pc yes no := by
  rcases h with rfl | ⟨insts,_,rfl⟩
  · exact gate
  let d := dispatchFor p (nameInstances p insts)
  let lift := fun i => calls d.methods d.names [] i (!q.decl.params.isEmpty)
  obtain ⟨r,index⟩ := Vive.Core.SSA.build_reads q.decl (q.code.map lift) d.signatures (fun _ => []) pc
  change (bindCalls d [] q).code[pc]? = _ at index
  unfold Gate at gate
  rw [Array.getElem?_map,gate] at index
  exact index

structure Review (p : Checked) (q : CheckedProc) (pc yes no : Nat) where
  safety : Checked
  trace : ∃ unit visits, unit.checked = p ∧ Safety unit safety visits
  caller : CheckedProc
  found : safety.findProc? caller.decl.name = some caller
  source : Rebound p q caller
  gate : Gate caller pc yes no
  claims : Resolved safety caller pc

theorem review (h : Vive.Core.check source = .ok p) (proc : q ∈ p.procs)
    (gate : Gate q pc yes no) : Nonempty (Review p q pc yes no) := by
  have found := Vive.Core.findDecl?_named (Vive.Core.check_unique h) proc
  obtain ⟨unit,s,visits,rfl,stage,table,read,_⟩ := Vive.Core.check_requirements h
  obtain ⟨t,index,selected⟩ := worker_image stage found
  have member : t ∈ s.procs := (Vive.Core.findDecl?_member index).1
  have starts := rebound selected gate
  exact ⟨⟨s,⟨unit,visits,rfl,stage⟩,t,index,selected,starts,accepted read member starts⟩⟩

theorem ordinary (h : Vive.Core.check source = .ok p) (plain : Ordinary p) (proc : q ∈ p.procs)
    (gate : Gate q pc yes no) : Resolved p q pc := by
  obtain ⟨unit,s,_,rfl,stage,_,read,_⟩ := Vive.Core.check_requirements h
  rw [(stage.ordinary plain).1] at read
  exact accepted read proc gate

end ViveProofs.CoreSyntax.Protocol.Parallel
