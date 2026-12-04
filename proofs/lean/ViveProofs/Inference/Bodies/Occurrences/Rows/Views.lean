-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Publication
import ViveProofs.Inference.Bodies.Output.Table

/-! The unique source report determines the emitted
    chart. Corresponding declarations carry that
    chart across a reordering of the source list. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open Finalization (visible Chart)

def observe (f : CheckedFunction) := (Output.location f,visible f)

def SameReports (a b : CheckedModule) :=
  Output.ofEnv a.types = Output.ofEnv b.types ∧ (a.functions.toList.map observe).Perm (b.functions.toList.map observe)

namespace Rules

private noncomputable def choice (s : Rules) (w : Work) : Chart := by
  classical
  exact if h : ∃ r, Chosen s w r then h.choose.chart else ⟨fun _ => none,fun _ => none,#[],boolTy⟩

private theorem value (h : Chosen s w r) : choice s w = r.chart := by
  have any : ∃ r, Chosen s w r := ⟨r,h⟩
  unfold choice
  rw [dif_pos any,any.choose_spec.unique h]

private theorem selected (h : Delivered s vs fs) (p : Chosen s = Chosen t) :
    fs.toList.map observe = vs.toList.map fun w => (Output.source w,choice t w) := by
  apply List.ext_getElem
  · simpa using h.1.symm
  intro i hi hj
  have a : i < vs.size := by simpa using hj
  have b : i < fs.size := by simpa using hi
  obtain ⟨e,_,sel,eq⟩ := h.2 i a b
  rw [p] at sel
  simpa [observe,e] using ((value sel).trans eq).symm

theorem permutes {xs ys : Array Work} (eq : xs.toList.Perm ys.toList) (chosen : Chosen t = Chosen s)
    (h : Delivered s xs fs) (k : Delivered t ys gs) :
    (fs.toList.map observe).Perm (gs.toList.map observe) := by
  rw [selected h rfl,selected k chosen]
  exact eq.map _

end Rules

end ViveProofs.Inference.Bodies.Occurrences.Rows
