-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Evaluation
import Vive.Core.Reference.Provider.Call

/-!
# VC-001 · Integer instructions in the reference machine

An instruction may use its destination as an operand. The operand hypotheses
refer to the incoming frame. On success the stored value can be read by the
next instruction in Core's word encoding. Refusal takes the second edge and
retains the whole frame of slots. The continuation theorem includes foreign
calls and faults later in the execution.
-/

namespace ViveProofs.Arithmetic
open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine

/-- A representable integer can be read back from its Core carrier, including the
    octet carrier used for the full unsigned eight-bit domain. -/
theorem read_stored (fits : InRange d.rep n)
    (here : slots[i]? = some (some (integerValue d (intWord n)))) :
    readInteger slots (.reg i) = .ok (intWord n) := by
  by_cases octet : d = IntDomain.octet
  · subst d
    have exactOctet : (intWord n).toUInt8.toUInt64 = intWord n := by
      simp [InRange, IntRep.lower, IntRep.upper, IntDomain.octet, IntDomain.full,
        IntRep.bits, IR.WordWidth.bits] at fits
      apply UInt64.toNat_inj.mp
      simp [intWord]
      omega
    simp [readInteger, liveAt, here, integerValue, pure, Except.pure, bind, Except.bind, exactOctet]
  · simp [readInteger, liveAt, here, integerValue, pure, Except.pure, bind, Except.bind, octet]

/-- A successful in-bounds write exposes the exact result to the next
    instruction and preserves every other cell. -/
theorem integer_write (slots : Slots) (inside : dst < slots.size)
    (valid : Representable op.dst) (ok : meaning op a b = some n) :
    let updated := slots.set! dst (some (integerValue op.dst (intWord n)))
    readInteger updated (.reg dst) = .ok (intWord n) ∧
      ∀ j, j ≠ dst → updated[j]? = slots[j]? := by
  constructor
  · apply read_stored (meaning_range valid ok)
    simp [Array.set!_eq_setIfInBounds, inside]
  · intro j apart
    simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne apart.symm]

/-- Continue a resolved Core instruction at the edge chosen by its mathematical
    result. The destination uses the declared integer carrier. -/
def successor (f : Frame) (d : IntDomain) (dst yes no : Nat) : Option Int → Frame
  | none => { f with pc := no }
  | some n => { f with pc := yes, slots := f.slots.set! dst (some (integerValue d (intWord n))) }

/-- The machine reads both operands before writing the destination. The
    mathematical result selects the continuation. Both branches preserve
    memory and the call stack. -/
theorem advance_integer (f : Frame)
    (site : f.proc.code[f.pc]? = some (.step (.scalar dst (.integer op lhs rhs)) yes no))
    (valid : Representable op.dst) (ha : InRange op.src a) (hb : InRange op.rightRep b)
    (left : readInteger f.slots lhs = .ok (intWord a))
    (right : readInteger f.slots rhs = .ok (intWord b)) :
    advance p policy f stack mem =
      .ok (.next (successor f op.dst dst yes no (meaning op a b)) stack mem) := by
  cases h : meaning op a b <;>
    simp [advance, site, runOp, scalarResult, left, right, eval_eq op a b valid ha hb, h, successor,
      pure, Except.pure, bind, Except.bind]

private theorem step_eq (ran : advance p policy f stack mem = .ok predicted)
    (step : Provider.Step p policy oracle f stack mem host next final) :
    next = predicted ∧ final = host := by
  cases step with
  | ordinary raw => exact ⟨Except.ok.inj (raw.symm.trans ran), rfl⟩
  | foreign call => exact (call.no_ordinary policy predicted ran).elim

/-- A deterministic ordinary step has exactly the completed executions of
    its successor under any provider. -/
theorem continuation_iff (ran : advance p policy f stack mem = .ok (.next next stack' mem')) :
    Provider.Execution p policy oracle f stack mem host result final state ↔
      Provider.Execution p policy oracle next stack' mem' host result final state := by
  constructor
  · intro execution
    cases execution with
    | stop last => cases (step_eq ran last).1
    | next first suffix =>
      obtain ⟨same, provider⟩ := step_eq ran first
      cases same
      cases provider
      exact suffix
  · intro suffix
    exact .next (.ordinary ran) suffix

/-- In any surrounding program, starting at an integer instruction permits
    exactly the completed executions of its mathematical successor, with the
    same provider state, final memory and terminal result. -/
theorem execution_integer_iff (f : Frame)
    (site : f.proc.code[f.pc]? = some (.step (.scalar dst (.integer op lhs rhs)) yes no))
    (valid : Representable op.dst) (ha : InRange op.src a) (hb : InRange op.rightRep b)
    (left : readInteger f.slots lhs = .ok (intWord a))
    (right : readInteger f.slots rhs = .ok (intWord b)) :
    Provider.Execution p policy oracle f stack mem host result final state ↔
      Provider.Execution p policy oracle (successor f op.dst dst yes no (meaning op a b))
        stack mem host result final state :=
  continuation_iff (advance_integer f site valid ha hb left right)

end ViveProofs.Arithmetic
