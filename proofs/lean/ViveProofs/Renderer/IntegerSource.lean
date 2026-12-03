-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.IntegerSource.Emission
import ViveProofs.Renderer

/-! Universal readback of generated checked integer C statements
    and their execution at a typed source instruction. -/
namespace ViveProofs.Renderer.IntegerSource
open Vive.Core

open Native Reference Reference.Machine Arithmetic
open Vive.C.Scalar
open Vive.C (label)

variable {e : Emitter} {pc dst yes no : Nat} {op : IntOp} {x y : Arg}

/-- The inspected fragment and the instruction emitted in an arbitrary
    surrounding code block are the same scalar C program. -/
theorem all_targets (c : ScalarC.Emission e pc dst op x y yes no) :
    ∃ stmt, Instructions.emitOp e plans pc (.scalar dst (.integer op x y)) yes no mode gate narrow = .ok stmt ∧
      ∀ uses, Parser.parseFragment (Statement.plain uses stmt) = Parser.parseFragment c.text := by
  obtain ⟨stmt,args,emit,inputs,parse⟩ := issued (e := e) (x := x) (y := y) (dst := dst)
    (yes := yes) (no := no) (plans := plans) (pc := pc) (body := mode) (gate := gate)
    (narrow := narrow) c.certificate.selected
  cases Option.some.inj (inputs.symm.trans c.certificate.inputs)
  exact ⟨stmt,emit,fun uses => (parse uses).parse.trans c.certificate.parsed.symm⟩

/-- Every reachable checked integer instruction emits a C statement
    whose execution in a matching physical store advances to the
    reference successor. A successful result writes the arithmetic
    value to its slot. Refusal preserves the entire store. -/
theorem instruction (checked : op.fn.checked)
    (site : e.proc.code[pc]? = some (.step (.scalar dst (.integer op x y)) yes no))
    (typed : Typing.WellTyped e.graph root notes)
    (here : AtIntegerFrame e.graph root notes ⟨e.proc,pc,slots⟩)
    (live : Encodes (ScalarC.homes e) addr store slots)
    (loc : (ScalarC.homes e).place dst = some out)
    (writable : Writable store addr out op.dst.rep)
    (apart : Apart (ScalarC.homes e) addr slots dst out) :
    ∃ stmt a b,
      Instructions.emitOp e plans pc (.scalar dst (.integer op x y)) yes no mode gate narrow = .ok stmt ∧
      IntegerInputs slots op x y a b ∧
      let value := meaning op a b
      let next := successor ⟨e.proc,pc,slots⟩ op.dst dst yes no value
      let effect := finish store addr out op.dst.rep (label yes) (label no) value
      (∀ uses, execText (Statement.plain uses stmt) addr store = some effect) ∧
      effect.label = label next.pc ∧ Encodes (ScalarC.homes e) addr effect.store next.slots ∧
      advance e.graph policy ⟨e.proc,pc,slots⟩ stack mem = .ok (.next next stack mem) ∧
      AtIntegerFrame e.graph root notes next := by
  have ok : (ScalarC.inspect? e pc dst op x y yes no).isSome := (inspect_iff ..).trans checked
  let cert := (ScalarC.inspect? e pc dst op x y yes no).get ok
  have home := (Renderer.operands cert.certificate.inputs).2.2
  cases Option.some.inj (loc.symm.trans home)
  obtain ⟨a,b,inputs,exec,rest⟩ := rendered_step (policy := policy) (stack := stack) (mem := mem)
    cert site typed here live writable apart
  obtain ⟨stmt,emit,same⟩ := all_targets (plans := plans) (mode := mode) (gate := gate) (narrow := narrow) cert
  refine ⟨stmt,a,b,emit,inputs,fun uses => ?_,rest⟩
  rw [execText,same uses]
  exact exec

end ViveProofs.Renderer.IntegerSource
