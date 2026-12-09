-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Prefix.Inputs
import Vive.Core.Native.ViewC.Group.Bounded
import Vive.Core.Native.ViewC.Seeking.Inputs
import Vive.Core.Native.ViewC.SpanCopy.Inputs
import Vive.Core.Native.ViewC.Lanes.Inputs
import Vive.Core.Native.ViewC.Group.Mapping
import Vive.Core.Native.ViewC.Group.Rectangle
import Vive.Core.Native.ViewC.Group.Paint
import Vive.Core.Native.ViewC.Group.Scan
import Vive.Core.Native.ViewC.Group.Capacity
import Vive.Core.Native.ViewC.Group.Preheader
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

inductive Choice (root : String) (f : Member p texts) (pc : Nat) : Instr → C.Views.Block → C.Views.Edges → Prop where
  | seeking (check : Native.ViewC.Seeking.Ready f pc t) : Choice root f pc ins (.seeking t) ⟨t.direct,t.direct⟩
  | spanCopy (check : Native.ViewC.SpanCopy.Ready f pc t) : Choice root f pc ins (.spanCopy t) ⟨t.fallback,t.fallback⟩
  | lanes (check : Native.ViewC.Lanes.Ready f pc t) : Choice root f pc ins (.lanes t) ⟨t.fallback,t.fallback⟩
  | scan (check : ScanCheck f root t i j) : Choice root f pc (.step (.cmp .lt (.reg i) (.reg j)) y n) (.scan t) t.choices
  | copying (check : CopyCheck f t i j) : Choice root f pc (.step (.cmp .lt (.reg i) (.reg j)) y n) (.copying t) ⟨t.fallback,t.fallback⟩
  | rectangle (check : RectangleCheck f pc t) : Choice root f pc ins (.rectangle t) ⟨t.fallback,t.fallback⟩
  | affine (check : AffineCheck root f pc t) : Choice root f pc ins (.affine t) ⟨t.fallback,t.fallback⟩
  | mapping (check : MapCheck f t i j) : Choice root f pc (.step (.cmp .lt (.reg i) (.reg j)) y n) (.mapping t) ⟨t.fallback,t.fallback⟩
  | paint (check : PaintCheck f p_ i j) : Choice root f pc (.step (.cmp .lt (.reg i) j) y n) (.fill p_) ⟨p_.fallback,p_.fallback⟩
  | preheader (h : Preheader.Ready f pc g.toGuard) : Choice root f pc ins (.preheader g) g.edges
  | gate (h : ready f.worker.vars ins t.count) : Choice root f pc ins (.gate t) t.edges
  | loop (h : C.Views.Counted.Loop.shape t f.worker i j) : Choice root f pc (.step (.cmp .lt (.reg i) (.reg j)) y n) (.counted t) t.gate.edges
  | tile (s : C.Views.Tiling.Strip) (shape : s.shape f.worker.vars) (body : s.loop.shape f.worker i j)
      (view : Accessible f s.limits) : Choice root f pc (.step (.cmp .lt (.reg i) (.reg j)) y n) (.tiled s) s.loop.gate.edges
  | bounded (h : BoundedCheck f d i j) : Choice root f pc (.step (.cmp .lt (.reg i) (.reg j)) y n) (.bounded d) d.edges

  | memmove (check : FullCopy f plan i) : Choice root f pc (.step (.cmp .eq (.reg i) z) y n) (.memmove plan) plan.edges
  | relocate (check : Relocation f plan i) : Choice root f pc (.step (.cmp .eq (.reg i) z) y n) (.relocate plan)
      ⟨plan.fallback,plan.fallback⟩
  | capacity (count : ready f.worker.vars (.step (.cmp op a (.reg j)) y n) c.trip.count)
      (valid : CapacityCheck f c j) : Choice root f pc (.step (.cmp op a (.reg j)) y n) (.capacity c) c.trip.edges

  | prefixScan (check : Native.ViewC.Prefix.Ready f pc t) : Choice root f pc ins (.prefixScan t) ⟨t.fallback,t.fallback⟩

def choice? (root : String) (f : Member p texts) (pc : Nat) (ins : Instr) (b : C.Views.Block) : Option {t // Choice root f pc ins b t} :=
  match ins,b with
  | _,.seeking t => do return ⟨_,.seeking (← Native.ViewC.Seeking.check f pc t)⟩
  | _,.spanCopy t => do return ⟨_,.spanCopy (← Native.ViewC.SpanCopy.check f pc t)⟩
  | _,.prefixScan t => do return ⟨_,.prefixScan (← Native.ViewC.Prefix.check f pc t)⟩
  | _,.lanes t => do return ⟨_,.lanes (← Native.ViewC.Lanes.check f pc t)⟩
  | .step (.cmp .lt (.reg i) (.reg j)) ..,.scan t => do
    return ⟨_,.scan (← scanCheck? f root t i j)⟩
  | .step (.cmp .lt (.reg i) (.reg j)) ..,.copying t => do
    return ⟨_,.copying (← copyCheck? f t i j)⟩
  | _,.rectangle t => do return ⟨_,.rectangle (← rectangleCheck? f pc t)⟩
  | _,.affine t => do return ⟨_,.affine (← affineCheck? root f pc t)⟩
  | .step (.cmp .lt (.reg i) (.reg j)) ..,.mapping t => do
    return ⟨_,.mapping (← mapCheck? f t i j)⟩
  | .step (.cmp .lt (.reg i) j) ..,.fill t => do
    return ⟨_,.paint (← paintCheck? f t i j)⟩
  | _,.preheader g => do return ⟨_,.preheader (← Preheader.ready? f pc g.toGuard).down⟩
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
  | .step (.cmp .eq (.reg i) _) ..,.memmove plan => do
    return ⟨_,.memmove (← fullCopy? f plan i)⟩
  | .step (.cmp .eq (.reg i) _) ..,.relocate plan => do
    return ⟨_,.relocate (← relocation? f plan i)⟩
  | .step (.cmp op a (.reg j)) y n,.capacity c => do
    if h : ready f.worker.vars (.step (.cmp op a (.reg j)) y n) c.trip.count then
      let ok ← capacityCheck? f c j
      return ⟨_,.capacity h ok⟩
    none
  | _,_ => none

theorem Choice.includes (h : Choice root f pc ins b t) (edge : l ∈ [t.yes,t.no]) : l ∈ b.targets := by
  cases h <;> try exact edge
  case scan =>
    simp [C.Views.Block.targets,C.Views.Scan.Plan.choices] at *
    rcases edge with rfl | rfl <;> simp
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at edge
    exact List.mem_cons.mpr (.inl edge)

end Vive.Core.Native.ViewC.Group
