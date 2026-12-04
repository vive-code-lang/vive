-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Group.Decomposition

/-! The shared constraint check factors into one condition per
    procedure. Among the worlds that type all the bodies,
    every procedure must have one permitted requirement list. -/
namespace ViveProofs.Inference.Bodies.Group
open Vive.Surface Vive.Surface.Elaboration Unification

def Regular (inputs : World → Prop) (env : TypeEnv) (binder : Option Ty) (ws : List Work) :=
  ∀ a ∈ ws, ∀ w v xs ys, inputs w → inputs v → Procedure env binder a w xs → Procedure env binder a v ys →
    xs.length = ys.length

theorem regular (h : Profile allowed q ws) : Regular (Alternatives q (world q)) q.env q.binder? ws.toList := by
  intro a mem w v xs ys hw hv x y
  have built := procedure h.start (h.rows a (Array.mem_toList.mp mem))
  have one : Solution q (RuleOf q.env q.binder? a) w () xs := ⟨hw,x⟩
  have two : Solution q (RuleOf q.env q.binder? a) v () ys := ⟨hv,y⟩
  obtain ⟨_,_,run⟩ := (possible built).mpr ⟨_,_,_,one⟩
  rw [run] at built
  obtain ⟨cs,r⟩ := built
  obtain ⟨_,_,_,left⟩ := (solutions r h.start.inputs.captures).mp one
  obtain ⟨_,_,_,right⟩ := (solutions r h.start.inputs.captures).mp two
  simp [←left,←right,demands]

def decomposition (env : TypeEnv) (b : Option Ty) : Decomposition :=
  ⟨Procedure env b,Joint env b,empty,next,fun {_ ws} => all ws⟩

theorem factors {inputs : World → Prop} (ws : List Work) (regular_ : Regular inputs env b ws)
    (hw : inputs w) (hv : inputs v) (left : ∃ ds, Joint env b w ws ds) (right : ∃ ds, Joint env b v ws ds) :
    Agreement env (Joint env b · ws) w v ↔ ∀ a ∈ ws, Agreement env (Procedure env b a) w v :=
  (decomposition env b).factors ws regular_ hw hv left right

def Whole (inputs : World → Prop) (env : TypeEnv) (b : Option Ty) (ws : List Work) (w : World) :=
  inputs w ∧ ∀ a ∈ ws, ∃ ds, Procedure env b a w ds

theorem whole_iff : Whole inputs env b ws w ↔ inputs w ∧ ∃ ds, Joint env b w ws ds := by rw [Whole,all]

def Uniform (inputs : World → Prop) (env : TypeEnv) (b : Option Ty) (ws : List Work) :=
  ∃ w, Whole inputs env b ws w ∧ ∀ v, Whole inputs env b ws v →
    ∀ a ∈ ws, Agreement env (Procedure env b a) w v

theorem per_body (h : Regular inputs env b ws) :
    PrincipalType inputs (fun w _ => Joint env b w ws) env () ↔ Uniform inputs env b ws :=
  (decomposition env b).per_body h

theorem uniform_order (eq : EqualMembers ws vs) :
    Uniform inputs env b ws.toList ↔ Uniform inputs env b vs.toList := by
  unfold EqualMembers at eq
  simp only [Uniform,Whole,Array.mem_toList,eq]

end ViveProofs.Inference.Bodies.Group
