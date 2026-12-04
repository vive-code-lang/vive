-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Symbolic.Cells

namespace Vive.C.Objects.Managed.Symbolic
open Service.Body
open Service.Body.Objects
open Storage (Types Location Data)

/-- Transport every successful result under an instantiation of
    symbolic inputs. Failed abstract operations establish no fact. -/
def Through (f : α → β) (x : Option α) (y : Option β) :=
  ∀ {v}, x = some v → y = some (f v)

theorem Through.failed : Through f none y := by intro _ h; cases h

theorem Through.refl : Through id x x := fun h => h

theorem Through.returns (h : y = f x) : Through f (some x) (some y) := by
  intro z hit
  cases hit
  rw [h]

theorem Through.bind (h : Through g a b) (k : ∀ x, Through f (u x) (v (g x))) :
    Through f (a >>= u) (b >>= v) := by
  intro z hit
  obtain ⟨x,go,rest⟩ := Option.bind_eq_some.mp hit
  exact Option.bind_eq_some.mpr ⟨_,h go,k _ rest⟩

theorem Through.static (k : ∀ x, Through f (u x) (v x)) : Through f (a >>= u) (a >>= v) :=
  Through.bind Through.refl k

theorem Through.foldl (ys : List γ) (step : ∀ s x, Through f (u s x) (v (f s) x)) :
    Through f (ys.foldlM u s) (ys.foldlM v (f s)) := by
  induction ys generalizing s with
  | nil => exact Through.returns rfl
  | cons x xs ih => exact Through.bind (step s x) (fun _ => ih)

theorem Through.foldInputs (ys : List γ) (step : ∀ s x, Through f (u s x) (v (f s) (g x))) :
    Through f (ys.foldlM u s) ((ys.map g).foldlM v (f s)) := by
  induction ys generalizing s with
  | nil => exact Through.returns rfl
  | cons x xs ih => exact Through.bind (step s x) (fun _ => ih)

theorem Through.inputs (ys : List γ) (step : ∀ x, Through f (u x) (v (g x))) :
    Through (List.map f) (ys.mapM u) ((ys.map g).mapM v) := by
  induction ys with
  | nil => simp [Through]
  | cons x xs ih =>
    simp only [List.map_cons,List.mapM_cons]
    apply Through.bind (step x)
    intro y
    apply Through.bind ih
    intro ys
    apply Through.returns
    rfl

def last (e : Env) (x : α × World) := (x.1,fill e x.2)
def first (e : Env) (x : World × α) := (fill e x.1,x.2)
def active (e : Env) (a : Active) := {a with world := fill e a.world}

def status (e : Env) : Status → Status
  | .returned c s w => .returned c s (fill e w)
  | .active a => .active (active e a)
  | .waiting a => .waiting (active e a)

theorem load_to : Through id (Objects.load ts w l) (Objects.load ts (fill e w) l) := loaded

theorem store_to : Through (fill e) (Objects.store ts w l v) (Objects.store ts (fill e w) l v) := stored

theorem life : (fill e w).life = w.life := rfl

theorem regions : (fill e w).regions = w.regions := rfl

theorem serial : (fill e w).serial = w.serial := rfl

theorem cellCount : (fill e w).cells.size = w.cells.size := width

theorem binding : Objects.binding f (fill e w) name = Objects.binding f w name := rfl

end Vive.C.Objects.Managed.Symbolic
