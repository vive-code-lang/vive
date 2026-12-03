-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Emission
import ViveProofs.Renderer.Floating.Computation
import ViveProofs.Renderer.Floating.Storage

/-!
# VC-007 · Refinement of an emitted floating-point C block

A matching fragment has the same source operands, carrier type,
destinations and labels as the Core instruction. `matched_exec`
proves its result in the scalar C model under a primitive operation
contract. `emitted_step` starts with the actual C text issued by
`Instructions.emitOp` and a corresponding Core frame. For any
conforming target it gives a permitted Core step, the C branch and
write, and the correspondence of all subsequent live values.
`emitted_reference` specializes to the canonical arithmetic profile.

The correspondence between logical slots and C places, writable
destination, valid C objects, and the platform's result contract are
premises. A successful write requires a separate physical address for
each other live slot in the conclusion about the whole frame.
-/

namespace ViveProofs.Renderer.Floating

open Vive.Core Native
open Vive.C.Scalar (CType Place State Address Store Cell Exit put)
open Vive.C.Floating (Platform Fragment execText)
open Arithmetic.Floating (Prediction)
open Native.ScalarC (Homes)
open Native.FloatingC (Match resultType)

variable {addr : Address} {store : Store} {block : Fragment} {h : Homes}

/-- The physical destination exists with the required carrier and is writable. -/
def Ready (h : Homes) (addr : Address) (store : Store) (dst : Nat) (op : ScalarInstr) :=
  ∃ t, resultType op = some t ∧ Destination h addr store dst t

def exit (addr : Address) (store : Store) (dst : Place) (yes no : String) (v : Option Reference.Value) : Exit :=
  ⟨if v.isSome then yes else no, install addr store dst v⟩

private theorem write (place : Place) (current : store (addr place) = some cell)
    (type_ : cell.ty = t) (writable : cell.writable) (repr : representation v = some ⟨t, n⟩) :
    (State.enter [] store).write addr (.outer place) n =
      some (State.enter [] (install addr store place (some v))) := by
  have fits : t.Fits n := representation_fits repr
  simp [State.write, State.enter, State.lookup, current, type_, writable, guard, convert_id fits, install, repr]

private theorem Performs.exec (performed : Performs host (lookup addr store) block.rhs block.branch no t v)
    (target : store (addr block.dst) = some cell) (type_ : cell.ty = t) (writable : cell.writable) :
    block.exec host addr store = some (exit addr store block.dst block.next no v) := by
  cases performed with
  | refuse redirected =>
    simp [Fragment.exec, redirected, exit, install]
  | assign valid computed same =>
    have written := write _ target type_ writable same
    simp [Fragment.exec, valid, computed, written, exit]
    rfl

/-- The parsed C statement yields a value in the supplied profile and
    writes its representation at the destination on success. -/
theorem matched_exec (matched : Match h dst op yes no block) (model : Contract host choose)
    (inputs : Inputs h (lookup addr store) op pred) (ready : Ready h addr store dst op) :
    ∃ v, choose pred v ∧ block.exec host addr store = some (exit addr store block.dst yes no v) := by
  obtain ⟨target, rhs, branch, success⟩ := matched
  obtain ⟨t, result, place, cell, home, here, type_, writable⟩ := ready
  cases Option.some.inj (target.symm.trans home)
  obtain ⟨v, choice, evaluated⟩ := inputs.computes (no := no) model result rhs
  rw [branch] at evaluated
  exact ⟨v, choice, success ▸ evaluated.exec here type_ writable⟩

/-- The checked correspondence applies to the actual statement text. -/
theorem issued_exec (emitted : FloatingC.Emission e pc dst op yes no) (model : Contract host choose)
    (inputs : Inputs (ScalarC.homes e) (lookup addr store) op pred)
    (ready : Ready (ScalarC.homes e) addr store dst op) :
    ∃ v, choose pred v ∧ execText emitted.text host addr store =
      some (exit addr store emitted.certificate.block.dst (Vive.C.label yes) (Vive.C.label no) v) := by
  rw [execText, emitted.certificate.parsed]
  exact matched_exec emitted.certificate.valid model inputs ready

theorem emitted_reference (emitted : FloatingC.Emission e pc dst op yes no)
    (input : Arithmetic.Floating.Inputs slots op pred) (ref : pred.reference v)
    (stored : Represents (ScalarC.homes e) addr store slots)
    (ready : Ready (ScalarC.homes e) addr store dst op) :
    execText emitted.text canonical addr store =
      some (exit addr store emitted.certificate.block.dst (Vive.C.label yes) (Vive.C.label no) v) := by
  obtain ⟨w, hw, result⟩ := issued_exec emitted reference_contract (stored.inputs input) ready
  rwa [Prediction.unique input.valid hw ref] at result

theorem emitted_step (emitted : FloatingC.Emission e pc dst op yes no)
    (site : e.proc.code[pc]? = some (.step (.scalar dst op) yes no))
    (platform : IEEEPlatform host) (input : Arithmetic.Floating.Inputs slots op pred)
    (stored : Represents (ScalarC.homes e) addr store slots)
    (ready : Ready (ScalarC.homes e) addr store dst op)
    (inside : dst < slots.size) (apart : Separate (ScalarC.homes e) addr dst) :
    let f : Reference.Machine.Frame := ⟨e.proc, pc, slots⟩
    ∃ v, pred.permitted v ∧
      let out := exit addr store emitted.certificate.block.dst (Vive.C.label yes) (Vive.C.label no) v
      let next := Arithmetic.Floating.successor f dst yes no v
      execText emitted.text host addr store = some out ∧
        Reference.Machine.Permitted p policy f stack mem (.next next stack mem) ∧
        Represents (ScalarC.homes e) addr out.store next.slots := by
  obtain ⟨v, choice, result⟩ := issued_exec emitted platform.contract (stored.inputs input) ready
  have allowed := (Arithmetic.Floating.machine_permitted_iff (p := p) (policy := policy) (stack := stack)
    (mem := mem) (f := ⟨e.proc, pc, slots⟩) input.isFloating site).mpr ⟨pred, v, input, choice, rfl⟩
  exact ⟨v, choice, result, allowed,
    stored.install inside emitted.certificate.valid.1 apart v⟩

end ViveProofs.Renderer.Floating
