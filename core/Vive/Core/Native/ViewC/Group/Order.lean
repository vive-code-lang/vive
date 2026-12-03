-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Control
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
inductive Choice (w : C.Views.Worker) : Instr → C.Views.Block → C.Views.Ordered → Prop where
  | gate (h : ready w.vars ins t.count) : Choice w ins (.gate t) t
  | loop (h : C.Views.Counted.Loop.shape t w i j) : Choice w (.step (.cmp .lt (.reg i) (.reg j)) y n) (.counted t) t.gate

def choice? (w : C.Views.Worker) (ins : Instr) (b : C.Views.Block) : Option {t // Choice w ins b t} :=
  match ins,b with
  | ins,.gate t => if h : ready w.vars ins t.count then some ⟨t,.gate h⟩ else none
  | .step (.cmp .lt (.reg i) (.reg j)) ..,.counted t => if h : t.shape w i j then some ⟨t.gate,.loop h⟩ else none
  | _,_ => none

theorem Choice.edges (h : Choice w ins b t) : b.targets = [t.yes,t.no] := by cases h <;> rfl

end Vive.Core.Native.ViewC.Group
