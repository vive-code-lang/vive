-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Scope.Expressions

/-! An address projection agrees on the permitted objects and
    commutes with each write to them. -/
namespace ViveProofs.Renderer.Scoped
open Vive.C.Scalar Vive.C.Scalar.Scoped

structure Projection where
  inner : Address
  outer : Address
  cut : Store → Store
  allows : Object → Prop
  here : ∀ {p} s, allows (.outer p) → cut s (outer p) = s (inner p)
  assigned : ∀ {p} s x, allows (.outer p) → cut (put s (inner p) x) = put (cut s) (outer p) x

namespace Projection
variable {v : Projection} {s : State} {o : Object} {e : Expr}

abbrev Binds (v : Projection) (e : Expr) := ∀ x ∈ references e, v.allows x

def localState (v : Projection) (s : State) : State := {s with store := v.cut s.store}
def transferred (v : Projection) (s : Exit) : Exit := {s with store := v.cut s.store}

theorem object (allow : v.allows o) :
    (localState v s).lookup v.outer o = s.lookup v.inner o := by
  cases o with
  | temp => rfl
  | outer p => exact v.here s.store allow

theorem write (allow : v.allows o) :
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
    | outer p => simp [localState,v.assigned _ _ allow]

theorem expression (terms : v.Binds e) :
    e.eval ((localState v s).lookup v.outer) ops = e.eval (s.lookup v.inner) ops :=
  reads_value e fun o h => object (terms o h)

end Projection
end ViveProofs.Renderer.Scoped
