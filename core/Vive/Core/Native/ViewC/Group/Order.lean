-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Bounded
import Vive.Core.Native.ViewC.Group.Mapping
import Vive.Core.Native.ViewC.Group.Paint
import Vive.Core.Native.ViewC.Group.Scan
import Vive.Core.Native.ViewC.Group.Capacity
import Vive.Core.Native.ViewC.Group.Relocate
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

inductive Choice (root : String) (f : Member p texts) : Instr → C.Views.Block → C.Views.Edges → Prop where
  | scan (check : ScanCheck f root t i j) : Choice root f (.step (.cmp .lt (.reg i) (.reg j)) y n) (.scan t) t.choices
  | copying (check : CopyCheck f t i j) : Choice root f (.step (.cmp .lt (.reg i) (.reg j)) y n) (.copying t) ⟨t.fallback,t.fallback⟩
  | mapping (check : MapCheck f t i j) : Choice root f (.step (.cmp .lt (.reg i) (.reg j)) y n) (.mapping t) ⟨t.fallback,t.fallback⟩
  | paint (check : PaintCheck f p_ i j) : Choice root f (.step (.cmp .lt (.reg i) j) y n) (.fill p_) ⟨p_.fallback,p_.fallback⟩
  | gate (h : ready f.worker.vars ins t.count) : Choice root f ins (.gate t) t.edges
  | loop (h : C.Views.Counted.Loop.shape t f.worker i j) : Choice root f (.step (.cmp .lt (.reg i) (.reg j)) y n) (.counted t) t.gate.edges
  | tile (s : C.Views.Tiling.Strip) (shape : s.shape f.worker.vars) (body : s.loop.shape f.worker i j)
      (view : Accessible f s.limits) : Choice root f (.step (.cmp .lt (.reg i) (.reg j)) y n) (.tiled s) s.loop.gate.edges
  | bounded (h : BoundedCheck f d i j) : Choice root f (.step (.cmp .lt (.reg i) (.reg j)) y n) (.bounded d) d.edges

  | relocate (check : Relocation f plan i) : Choice root f (.step (.cmp .eq (.reg i) z) y n) (.relocate plan)
      ⟨plan.fallback,plan.fallback⟩
  | capacity (count : ready f.worker.vars (.step (.cmp op a (.reg j)) y n) c.trip.count)
      (valid : CapacityCheck f c j) : Choice root f (.step (.cmp op a (.reg j)) y n) (.capacity c) c.trip.edges

def choice? (root : String) (f : Member p texts) (ins : Instr) (b : C.Views.Block) : Option {t // Choice root f ins b t} :=
  match ins,b with
  | .step (.cmp .lt (.reg i) (.reg j)) ..,.scan t => do
    return ⟨_,.scan (← scanCheck? f root t i j)⟩
  | .step (.cmp .lt (.reg i) (.reg j)) ..,.copying t => do
    return ⟨_,.copying (← copyCheck? f t i j)⟩
  | .step (.cmp .lt (.reg i) (.reg j)) ..,.mapping t => do
    return ⟨_,.mapping (← mapCheck? f t i j)⟩
  | .step (.cmp .lt (.reg i) j) ..,.fill t => do
    return ⟨_,.paint (← paintCheck? f t i j)⟩
  | ins,.gate t => if h : ready f.worker.vars ins t.count then some ⟨_,.gate h⟩ else none
  | .step (.cmp .lt (.reg i) (.reg j)) ..,.counted t => if h : t.shape f.worker i j then some ⟨_,.loop h⟩ else none
  | .step (.cmp .lt (.reg i) (.reg j)) ..,.tiled s => do
    if h : s.shape f.worker.vars ∧ s.loop.shape f.worker i j then
      let view ← accessible? f s.limits
      return ⟨_,.tile s h.1 h.2 view.down⟩
    none
  | .step (.cmp .lt (.reg i) (.reg j)) ..,.bounded d => do
    let ok ← boundedCheck? f d i j
    return ⟨_,.bounded ok⟩
  | .step (.cmp .eq (.reg i) _) ..,.relocate plan => do
    return ⟨_,.relocate (← relocation? f plan i)⟩
  | .step (.cmp op a (.reg j)) y n,.capacity c => do
    if h : ready f.worker.vars (.step (.cmp op a (.reg j)) y n) c.trip.count then
      let ok ← capacityCheck? f c j
      return ⟨_,.capacity h ok⟩
    none
  | _,_ => none

theorem Choice.includes (h : Choice root f ins b t) (edge : l ∈ [t.yes,t.no]) : l ∈ b.targets := by
  cases h <;> try exact edge
  case scan =>
    simp [C.Views.Block.targets,C.Views.Scan.Plan.choices] at *
    rcases edge with rfl | rfl <;> simp
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at edge
    exact List.mem_cons.mpr (.inl edge)

end Vive.Core.Native.ViewC.Group
