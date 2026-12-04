-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Agenda

/-! Learning an equality changes class links and ranks. Every
    cell retains its original optional annotation, even if the
    two operands conflict. New anchors come from allocation. -/
namespace ViveProofs.Inference.Bodies.Checking
open Vive.Surface Vive.Surface.Elaboration Unification

def annotation (f : Forest) (i : Var) := (cell f.nodes i).type

theorem found (f : Forest) (i : Var) : annotation (f.find i).forest = annotation f := funext (f.find i).trace.types
theorem raised (f : Forest) (i : Var) : annotation (f.raise i) = annotation f := funext (raise_types f i)
theorem linked (f : Forest) (i j : Var) (h) : annotation (f.link i j h) = annotation f := funext (redirect_type f.nodes i j)

theorem joined (f : Forest) (i j : Var) (a b) : annotation (f.join i j a b).1 = annotation f := by
  unfold Forest.join
  dsimp only
  split
  · rw [linked,raised]
  · split <;> simp only [linked]

def returned : Except (Clash Forest) Forest → Forest
  | .ok next => next
  | .error e => e.state

theorem union (f : Forest) (i j : Var) (a b) : annotation (returned (f.union i j a b)) = annotation f := by
  unfold Forest.union
  dsimp only
  repeat' split
  all_goals simp only [returned,linked,joined]

theorem learned (f : Forest) (i j : Var) : annotation (f.learn i j).1 = annotation f := by
  let x := f.find i
  let y := x.forest.find j
  have h := union y.forest x.index y.index (y.trace.same (.root x.fixed)).fixed y.fixed
  have eq := h.trans ((found x.forest j).trans (found f i))
  unfold Forest.learn
  dsimp only
  cases z : y.forest.union x.index y.index (y.trace.same (.root x.fixed)).fixed y.fixed <;>
    rw [z] at eq <;> exact eq

def Within (p : Ty → Prop) (f : Forest) := ∀ i t, annotation f i = some t → p t

theorem Within.find (h : Within p f) (i : Var) : Within p (f.find i).forest := by unfold Within; rw [found]; exact h
theorem Within.learn (h : Within p f) (i j : Var) : Within p (f.learn i j).1 := by unfold Within; rw [learned]; exact h

theorem Within.push {ty : Option Ty} (h : Within p f) (anchor : ∀ t, ty = some t → p t) : Within p (f.push ty) := by
  intro i t hit
  simp only [annotation,Forest.push,cell_push] at hit
  split at hit
  · exact anchor _ hit
  · exact h i t hit

theorem Within.report (h : Within p f) (hit : Discovery.reported f i = some t) : p t := h _ _ hit

end ViveProofs.Inference.Bodies.Checking
