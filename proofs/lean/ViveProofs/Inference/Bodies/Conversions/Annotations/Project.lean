-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Annotations.Trace
import ViveProofs.Inference.Bodies.Conversions.Annotations.Source

/-! Projecting a selected source derivation onto the
    corresponding model reports preserves each
    component's exact list of operand requirements. -/
namespace ViveProofs.Inference.Bodies.Conversions.Annotations
open Vive.Surface Vive.Surface.Elaboration Unification

open Occurrences.Rows (Report)
open ViveProofs.Surface.Rewrite (Ordered Paired)

def Gives (s : Headers.Schema) (v : World) (out : Inferred → Report) (w : Work) (row : Inferred) (ds : List Demand) :=
  row.work = w ∧ Occurrences.Rows.Describes (catalog s v) w ds (out row)

def Fits (s : Headers.Schema) (ws : Array Work) (v : World) (out : Inferred → Report) (w : Work) (row : Inferred) :=
  row.work = w ∧ At s ws v w (out row)

theorem project (h : Recorded (Gives s v out) xs rows ds) (src : Permutation.Uses (selected s ws) v xs ds) :
    Ordered (Fits s ws v out) xs rows := by
  induction h with
  | nil => simp [Ordered]
  | cons first rest ih =>
    obtain ⟨xs,ys,left,right,eq⟩ := Permutation.next.mp src
    obtain ⟨r,record_⟩ := describes left
    have size := first.2.width record_
    have head_ := List.append_inj_left eq size
    have tail_ := List.append_inj_right eq size
    cases head_
    cases tail_
    exact Ordered.cons.mpr ⟨⟨first.1,_,left,first.2⟩,ih right⟩

theorem align {ws : Array Work} {rs : Array Inferred}
    (h : Recorded (Occurrences.Rows.annotation (Groups.destinations s) q σ) ws.toList rs.toList ds)
    (world_ : resolved (incoming s) (Groups.script s ws) (world q σ) () ds) :
    Paired (Fits s ws (world q σ) (fun r => Occurrences.Rows.emitted q r σ)) ws rs := by
  have chosen : Permutation.Uses (selected s ws) (world q σ) ws.toList ds :=
    (Permutation.selected Permutation.regular).mp world_
  have read_ : Recorded (Gives s (world q σ) (fun r => Occurrences.Rows.emitted q r σ)) ws.toList rs.toList ds := h
  simpa using (project read_ chosen).arrays

end ViveProofs.Inference.Bodies.Conversions.Annotations
