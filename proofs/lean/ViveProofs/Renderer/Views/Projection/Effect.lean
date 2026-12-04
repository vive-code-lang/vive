-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Projection.Storage
import ViveProofs.Renderer.Views.Steps
import Vive.C.Views.Worker.Writes

/-! If each demanded read has its required bits, a primitive in the
    physical frame makes the same edits and takes the same edge.
    The source and physical results coincide after the assignment
    conversions at the declared storage widths. -/
namespace ViveProofs.Renderer.Views.Projection
open Vive Core Native Reference
open C.Views (Vars)
open ViewC.Projection
open WordDemand (narrow project projectCell stored)
variable {s : Reference.Slots} {c : C.Views.Slots} {m : Memory} {vars : Vars}

def display (vars : Vars) (e : Effect) := {e with slots := represented vars e.slots}

@[simp] theorem write (i : Nat) (v : UInt64) :
    represented vars ((represented vars s).set! i (some (.word v))) =
      (represented vars s).set! i (some (.word (C.Views.convert (C.Views.word32 vars i) v))) := by
  rw [represented,WordDemand.project_set,WordDemand.project_twice]
  simp [projectCell]

theorem substitute {q : CheckedProc} {plan : StoredWord.Plan q} (needed : WordDemand.valid (mask vars) plan pc (.step op y n))
    (seen : Analysis.Visit (RawStep q policy) start pc s) (ran : runOp policy s m op = .ok e) :
    ∃ alt, runOp policy (represented vars s) m op = .ok alt ∧ display vars alt = display vars e := by
  obtain ⟨uses,hit,ok⟩ := WordDemand.reads_of_valid needed
  obtain ⟨r,run,same,heap,slots⟩ := WordDemand.step_of_reads seen hit ok ran
  refine ⟨r,run,?_⟩
  unfold display
  simp only [represented,same,heap,slots]

theorem finish (h : Follows b vars m c y n e locs) (norm : C.Views.Normalized vars c) :
    Follows b vars m c y n (display vars e) locs := by
  obtain ⟨out,ran,st,edit⟩ := h
  exact ⟨out,ran,projectStore st (C.Views.Normalized.statement norm ran),edit⟩

end ViveProofs.Renderer.Views.Projection
