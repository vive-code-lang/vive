-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Export.Region
import ViveProofs.Diagnostics.Debug.Export.Stream

/-! All retained PCs in a stepping export, including calls combined at a parallel launch. -/
namespace ViveProofs.Diagnostics.Debug
open Vive.Core

namespace Export
open Native
open Optimizer.Workers (SelectedFrame)
open Vive.Compiler.Rendered (Request)
open Reference.ParallelReturn (site_calls)

variable {files : Vive.Source.Files} {input : Checked} {req : Request} {root : String} {out : Vive.C.Export}
  {mode : Selector} {r : Receipt files input req root out mode} {w : WorkerPlan} {info : DebugInfo}

namespace Stream

variable (s : Stream r w info)

theorem admitted (member : gate ∈ s.sites) : Parallel.site w.proc gate.gate = .ok gate := by
  obtain ⟨pc,_,ok⟩ := Result.mapM_produced s.regions member
  rwa [(site_calls _ _ _ ok).1]

theorem gate_outside (member : gate ∈ s.sites) : Blocks.covered s.sites gate.gate = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨_,_,_,_,_,call⟩ := s.covered bad
  rw [(site_calls _ _ _ (s.admitted member)).2.1] at call
  cases Option.some.inj call

theorem retained_gate (member : gate ∈ s.sites) (inside : gate.inside pc) (live : (op,pc) ∈ s.code) :
    (.step .joinStart gate.leftPC gate.unstarted,gate.gate) ∈ s.code := by
  have read_ := s.admitted member
  obtain ⟨local_,visited,_⟩ := (CheckedProc.reachable_iff s.selected).mp live
  exact (CheckedProc.reachable_iff s.selected).mpr
    ⟨local_,(Region.closed read_).gate visited inside,(site_calls _ _ _ read_).2.1⟩

/-- The directly emitted PC, or the unique launch whose three
    private call nodes are combined into its block. -/
inductive Assigned (s : Stream r w info) (pc : Nat) : Nat → Prop where
  | own (direct : Blocks.covered s.sites pc = false) : Assigned s pc pc
  | launch (member : gate ∈ s.sites) (inside : gate.inside pc) : Assigned s pc gate.gate

theorem assigned (pc : Nat) : ∃ marker, s.Assigned pc marker := by
  cases h : Blocks.covered s.sites pc
  · exact ⟨pc,.own h⟩
  obtain ⟨gate,member,inside⟩ := List.any_eq_true.mp h
  exact ⟨_,.launch member inside⟩

private theorem distinct (h : Blocks.covered s.sites pc = false) (m : gate ∈ s.sites) (inside : gate.inside pc) : False := by
  have used : Blocks.covered s.sites pc := List.any_eq_true.mpr ⟨gate,m,inside⟩
  rw [h] at used
  contradiction

variable {s} {frame : SelectedFrame w.proc w.storedWords}

theorem Assigned.unique (a : s.Assigned pc i) (b : s.Assigned pc j) : i = j := by
  cases a with
  | own h =>
    cases b with
    | own => rfl
    | launch m p => exact (s.distinct h m p).elim
  | launch m p =>
    cases b with
    | own h => exact (s.distinct h m p).elim
    | launch n q => rw [Region.unique (s.admitted m) (s.admitted n) p q]

theorem Assigned.marker (h : s.Assigned pc i) (hit : (op,pc) ∈ s.code) :
    (∃ ins, (ins,i) ∈ s.code) ∧ Blocks.covered s.sites i = false := by
  cases h with
  | own out => exact ⟨⟨op,hit⟩,out⟩
  | launch m p => exact ⟨⟨_,s.retained_gate m p hit⟩,s.gate_outside m⟩

/-- Every retained instruction has a unique directly emitted block,
    including each of the private launch arms. Its original site and
    the displayed marker are both traced to source positions. -/
theorem placement (s : Stream r w info) (belongs : frame ∈ w.bodies) (hit : (op,pc) ∈ s.code) :
    ∃ line i marker, w.proc.decl.body[pc]? = some line ∧ Specialization.Point r.declarations.program input root line.location ∧
      s.Assigned pc i ∧ (∀ j, s.Assigned pc j → i = j) ∧ w.proc.decl.body[i]? = some marker ∧
      Specialization.Point r.declarations.program input root marker.location ∧ s.shows frame i (destination info marker.location) := by
  obtain ⟨line,found,source⟩ := (r.recorded s.member).pc (s.issued hit)
  obtain ⟨i,assigned⟩ := s.assigned pc
  obtain ⟨⟨ins,live⟩,external_⟩ := assigned.marker hit
  obtain ⟨row,pos,src,show_⟩ := s.position belongs live external_
  exact ⟨line,i,row,found,source,assigned,fun _ => assigned.unique,pos,src,show_⟩

end Stream
end Export

end ViveProofs.Diagnostics.Debug
