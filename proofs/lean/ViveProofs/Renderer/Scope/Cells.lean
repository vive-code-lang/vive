-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Scope.Projection

/-! A visible lvalue has the same address after forgetting the
    private cells. Reading and writing commute with this operation. -/
namespace ViveProofs.Renderer.Scoped
open Vive.C.Scalar Vive.C.Scalar.Scoped
variable {v : View} {s : State} {o : Object} {e : Expr}

def localState (v : View) (s : State) : State := {s with store := v.cut s.store}
def transferred (v : View) (s : Exit) : Exit := {s with store := v.cut s.store}

theorem here (mem : Store) (h : v.Inside p) : v.cut mem (v.outer p) = mem (v.inner p) := by
  simp [View.cut,clip,←h.1,h.2]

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

def projection (v : View) : Projection where
  inner := v.inner
  outer := v.outer
  cut := v.cut
  allows := v.Allows
  here s ok := here s ok
  assigned s x ok := by rw [←ok.1,assigned s x ok.2]

theorem object (allow : v.Allows o) :
    (localState v s).lookup v.outer o = s.lookup v.inner o :=
  (projection v).object allow

theorem write (allow : v.Allows o) :
    (localState v s).write v.outer o x = (s.write v.inner o x).map (localState v) :=
  (projection v).write allow

theorem expression (terms : v.Binds e) :
    e.eval ((localState v s).lookup v.outer) ops = e.eval (s.lookup v.inner) ops :=
  (projection v).expression terms

end ViveProofs.Renderer.Scoped
