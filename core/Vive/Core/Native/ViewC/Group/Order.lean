-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Available
import Vive.C.Views.Counted.Shape
import Vive.Core.Native.ViewC.Rules

/-! The loop dispatch computes a trip estimate from the same two
    operands that the source reads at the head of the loop. -/
namespace Vive.Core.Native.ViewC.Group
open C.Scalar (Expr)

def estimate (limit cursor : Expr) := Expr.cond (.binary .gt limit cursor) (.binary .sub limit cursor) (.literal .int 0)

def ready (vars : C.Views.Vars) : Instr → Expr → Prop
  | .step (.cmp _ a b) ..,e@(.cond (.binary .gt limit cursor) ..) =>
    e = estimate limit cursor ∧ vars.all (·.name != "laps") ∧
      ((ViewC.reads vars a cursor ∧ ViewC.reads vars b limit) ∨
       (ViewC.reads vars a limit ∧ ViewC.reads vars b cursor))
  | _,_ => False

instance : Decidable (ready vars ins count) := by unfold ready; split <;> infer_instance

inductive Choice (f : Member p texts) : Instr → C.Views.Block → C.Views.Ordered → Prop where
  | gate (h : ready f.worker.vars ins t.count) : Choice f ins (.gate t) t
  | loop (h : C.Views.Counted.Loop.shape t f.worker i j) : Choice f (.step (.cmp .lt (.reg i) (.reg j)) y n) (.counted t) t.gate
  | tile (s : C.Views.Tiling.Strip) (shape : s.shape f.worker.vars) (body : s.loop.shape f.worker i j)
      (view : Accessible f s.limits) : Choice f (.step (.cmp .lt (.reg i) (.reg j)) y n) (.tiled s) s.loop.gate

def choice? (f : Member p texts) (ins : Instr) (b : C.Views.Block) : Option {t // Choice f ins b t} :=
  match ins,b with
  | ins,.gate t => if h : ready f.worker.vars ins t.count then some ⟨t,.gate h⟩ else none
  | .step (.cmp .lt (.reg i) (.reg j)) ..,.counted t => if h : t.shape f.worker i j then some ⟨t.gate,.loop h⟩ else none
  | .step (.cmp .lt (.reg i) (.reg j)) ..,.tiled s => do
    if h : s.shape f.worker.vars ∧ s.loop.shape f.worker i j then
      let view ← accessible? f s.limits
      return ⟨_,.tile s h.1 h.2 view.down⟩
    none
  | _,_ => none

theorem Choice.edges (h : Choice f ins b t) : b.targets = [t.yes,t.no] := by cases h <;> rfl

end Vive.Core.Native.ViewC.Group
