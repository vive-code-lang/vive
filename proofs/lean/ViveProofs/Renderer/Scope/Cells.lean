-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Scope.Expressions

/-! A visible lvalue has the same address after forgetting the
    private cells. Reading and writing commute with this operation. -/
namespace ViveProofs.Renderer.Scoped
open Vive.C.Scalar Vive.C.Scalar.Scoped
variable {v : View} {s : State} {o : Object} {e : Expr}

def localState (v : View) (s : State) : State := {s with store := v.cut s.store}
def transferred (v : View) (s : Exit) : Exit := {s with store := v.cut s.store}

theorem here (mem : Store) (h : v.Inside p) : v.cut mem (v.outer p) = mem (v.inner p) := by
  simp [View.cut,clip,←h.1,h.2]

theorem object (allow : v.Allows o) :
    (localState v s).lookup v.outer o = s.lookup v.inner o := by
  cases o with
  | temp => rfl
  | outer p => exact here s.store allow

theorem assigned (s : Store) (x : Cell) (h : v.visible i) : v.cut (put s i x) = put (v.cut s) i x := by
  funext j
  by_cases eq : i = j
  · subst j; simp [View.cut,clip,put,h]
  · simp [View.cut,clip,put,eq]

theorem hidden (s : Store) (x : Cell) (h : v.visible i = false) : v.cut (put s i x) = v.cut s := by
  funext j
  by_cases eq : i = j
  · subst j; simp [View.cut,clip,put,h]
  · simp [View.cut,clip,put,eq]

theorem write (allow : v.Allows o) :
    (localState v s).write v.outer o x = (s.write v.inner o x).map (localState v) := by
  rw [State.write,State.write,object allow]
  cases hit : s.lookup v.inner o with
  | none => rfl
  | some c =>
    cases ok : c.writable
    · simp [ok,guard];rfl
    simp only [bind,Option.bind,ok,guard,↓reduceIte,pure]
    cases o with
    | temp => rfl
    | outer p => simp [localState,←allow.1,assigned _ _ allow.2]

theorem expression (terms : v.Binds e) :
    e.eval ((localState v s).lookup v.outer) ops = e.eval (s.lookup v.inner) ops :=
  reads_value e fun o h => object (terms o h)

end ViveProofs.Renderer.Scoped
