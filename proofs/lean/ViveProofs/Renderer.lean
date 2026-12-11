-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Compiler
import ViveProofs.Renderer.Floating
import Vive.Core.Native.ScalarC.Emission
import ViveProofs.Renderer.Header
import Vive.C.RuntimeHeader
import ViveProofs.Renderer.Shift.Link
import ViveProofs.Renderer.Product.Emission
import ViveProofs.Renderer.Rotation
import ViveProofs.Renderer.Words.Decisions
import ViveProofs.Renderer.Copying.Elements
import ViveProofs.Renderer.Copying.Range
import ViveProofs.Renderer.Copying.Words
import ViveProofs.Renderer.Owners.Runtime
import ViveProofs.Renderer.Compaction.Statements
import ViveProofs.Renderer.Compaction.Finish.Correspondence
import ViveProofs.Renderer.Compaction.Into.Session
import ViveProofs.Renderer.Compaction.Drain
import ViveProofs.Renderer.Exchange.Product
import ViveProofs.Renderer.BufferEnd.Step
import ViveProofs.Renderer.Variants
import ViveProofs.Renderer.Packed
import ViveProofs.Renderer.Slots
import ViveProofs.Renderer.Hosted
import ViveProofs.Renderer.Groups
import ViveProofs.Renderer.Control
import ViveProofs.Renderer.Peeling
import ViveProofs.Renderer.Motion
import ViveProofs.Renderer.Shared
import ViveProofs.Renderer.Scope.Preservation
import ViveProofs.Renderer.Target.Workers

/-!
# VC-001, VC-003 and VC-016 · Execution of rendered C integer statements

At a typed checked integer instruction, the ordinary emitter produces
a C compound statement and two outgoing jumps. The validator reads the
entire C text with an independent parser. When validation succeeds,
the target semantics executes this text to the same continuation as
Reference, preserving the relation between objects and logical slots.
The preconditions concern the incoming frame and physical storage.
There is no assumption about the result of the C statement.
-/

namespace ViveProofs.Renderer
open Vive.Core Native Reference Reference.Machine Arithmetic
open Vive.C.Scalar
variable {e : Emitter} {addr : Address} {store : Store} {slots : Slots} {op : IntOp}
variable {dst pc yes no : Nat} {x y : Arg}

/-- Every generic instruction emission renders the identical text
    irrespective of its mode or additional access proofs. -/
theorem dispatch (certificate : ScalarC.Emission e pc dst op x y yes no) :
    (Instructions.emitOp e plans pc (.scalar dst (.integer op x y)) yes no mode gate narrow).map
      (fun stmt => Vive.C.Statement.renderLines [stmt]) = .ok certificate.text := by
  have emit := Compiler.renders certificate.certificate.selected
  have issued := certificate.issued
  unfold ScalarC.rendered at issued
  rw [emit] at issued ⊢
  exact issued

theorem matches_finish {f : Reference.Machine.Frame} (live : Encodes h addr store f.slots)
    (loc : h.place dst = some out) (apart : Apart h addr f.slots dst out)
    (fit : ∀ n, v = some n → InRange d.rep n) :
    let next := successor f d dst yes no v
    let effect := finish store addr out d.rep (Vive.C.label yes) (Vive.C.label no) v
    effect.label = Vive.C.label next.pc ∧ Encodes h addr effect.store next.slots := by
  cases v with
  | none => exact ⟨rfl,live⟩
  | some n => exact ⟨rfl,live.write loc apart (fit n rfl)⟩

/-- The complete C effect and Reference successor are determined by
    the same source operands. On success the C store writes exactly
    the destination object. On refusal it is the entire original store. -/
theorem rendered_step (certificate : ScalarC.Emission e pc dst op x y yes no)
    (site : e.proc.code[pc]? = some (.step (.scalar dst (.integer op x y)) yes no))
    (typed : Typing.WellTyped e.graph root notes)
    (here : AtIntegerFrame e.graph root notes ⟨e.proc,pc,slots⟩)
    (live : Encodes (ScalarC.homes e) addr store slots)
    (writable : Writable store addr certificate.certificate.args.dst op.dst.rep)
    (apart : Apart (ScalarC.homes e) addr slots dst certificate.certificate.args.dst) :
    ∃ a b, IntegerInputs slots op x y a b ∧
      let value := meaning op a b
      let next := successor ⟨e.proc,pc,slots⟩ op.dst dst yes no value
      let effect := finish store addr certificate.certificate.args.dst op.dst.rep
        (Vive.C.label yes) (Vive.C.label no) value
      execText certificate.text addr store = some effect ∧
      effect.label = Vive.C.label next.pc ∧ Encodes (ScalarC.homes e) addr effect.store next.slots ∧
      advance e.graph policy ⟨e.proc,pc,slots⟩ stack mem = .ok (.next next stack mem) ∧
      AtIntegerFrame e.graph root notes next := by
  obtain ⟨a,b,inputs,step,_,valid⟩ := reachable_integer typed here site
  let c := certificate.certificate
  have checked : op.fn.checked := by rw [← Compiler.checked_plan_iff, c.selected]; rfl
  have reads := live.reads c.inputs writable inputs
  have agree := matches_finish (yes := yes) (no := no) (f := ⟨e.proc,pc,slots⟩)
    (v := meaning op a b) live (operands c.inputs).2.2 apart (fun _ ok => meaning_range inputs.valid ok)
  exact ⟨a,b,inputs,checked_text c (inputs.same checked) inputs.valid reads,agree.1,agree.2,step,valid⟩

end ViveProofs.Renderer
