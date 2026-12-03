-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Word.Evaluation
import ViveProofs.Arithmetic.Reachability
import ViveProofs.Arithmetic.Physical

/-!
# Word operations in a typed graph

A word slot uses the full unsigned 64-bit integer domain. Static operand
rules and the live slot invariant provide both inputs at a reached site.
The instruction writes its mathematical result before entering its
success continuation. The new slots satisfy that continuation's typing.
-/

namespace ViveProofs.Arithmetic
open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine

/-- Obtain a raw word operand from the typing rules of an instruction.
    Fixed integer instructions have their own operand rule. -/
theorem IntegerFrame.read_arg (aligned : IntegerFrame g held slots)
    {instr : Op} (raw : (instr matches .scalar _ (.integer ..)) = false)
    (operands : Typing.HasOperands g instr) (reads : Typing.Reads g held instr)
    (used : ∀ i, arg = .reg i → i ∈ (Typing.operands instr).2) :
    ∃ n, readArg slots arg = .ok n := by
  cases arg with
  | lit w => exact ⟨w, rfl⟩
  | reg i =>
    have use := used i rfl
    obtain ⟨bound, ty⟩ := operands.2.2 i use
    have ty := ty.resolve_left (fun h => Bool.noConfusion (raw.symm.trans h))
    obtain ⟨_, stored⟩ := aligned.2 i .word bound (by rw [ty]; rfl)
    obtain ⟨n, _, haveWord⟩ := stored (reads.1 i use)
    change slots[i]? = some (some (.word (intWord n))) at haveWord
    exact ⟨intWord n, by simp [readArg, liveAt, haveWord, pure, Except.pure, bind, Except.bind]⟩

theorem IntegerFrame.put_word (aligned : IntegerFrame g held slots) (ty : g.ty dst = .word) (v : UInt64) :
    IntegerFrame g (held.setIfInBounds dst state) (slots.set! dst (some (.word v))) := by
  apply aligned.put
  intro d declared
  rw [ty] at declared
  cases Option.some.inj declared
  have bound := v.toNat_lt
  refine ⟨v.toNat, ?_, ?_⟩
  · simp [IntDomain.contains, IntDomain.word, IntDomain.full, IntRep.lower, IntRep.upper,
      IntRep.bits, IR.WordWidth.bits]
    omega
  · change Value.word v = .word (intWord v.toNat)
    congr 1
    apply UInt64.toNat_inj.mp
    rw [encode_nat]
    omega

namespace Word

/-- A binary instruction writes the destination and takes its success edge. -/
def successor (f : Frame) (dst yes : Nat) (n : Nat) : Frame :=
  { f with pc := yes, slots := f.slots.set! dst (some (.word n.toUInt64)) }

theorem advance_binary (f : Frame)
    (site : f.proc.code[f.pc]? = some (.step (.bin op dst lhs rhs) yes no))
    (left : readArg f.slots lhs = .ok a) (right : readArg f.slots rhs = .ok b) :
    advance p policy f stack mem =
      .ok (.next (successor f dst yes (meaning op a.toNat b.toNat)) stack mem) := by
  simp [advance, site, runOp, left, right, ← eval_eq, successor, pure, Except.pure, bind, Except.bind]

theorem execution_binary_iff (f : Frame)
    (site : f.proc.code[f.pc]? = some (.step (.bin op dst lhs rhs) yes no))
    (left : readArg f.slots lhs = .ok a) (right : readArg f.slots rhs = .ok b) :
    Provider.Execution p policy oracle f stack mem host result final state ↔
      Provider.Execution p policy oracle (successor f dst yes (meaning op a.toNat b.toNat))
        stack mem host result final state :=
  continuation_iff (advance_binary f site left right)

private theorem destination (types : Typing.HasOperands g (.bin op dst lhs rhs)) : dst < g.slots.size := by
  apply types.2.1 (.write, dst)
  cases lhs <;> cases rhs <;> exact List.mem_singleton_self _

private theorem stored_binary (f : Frame) (op : IR.Bin) (a b : UInt64) (inside : dst < f.slots.size) :
    let value := meaning op a.toNat b.toNat
    ∃ v, (successor f dst yes value).slots[dst]? = some (some (.word v)) ∧ v.toNat = value := by
  refine ⟨op.eval a b, ?_, eval_eq ..⟩
  simp [successor, ← eval_eq, Array.set!_eq_setIfInBounds, inside]

private theorem update_binary (g : Typing.Env) (held : Typing.Frame) (op : IR.Bin) (dst : Nat) (a b : Arg) :
    Typing.result g held (.bin op dst a b) true = held.setIfInBounds dst ((g.roots dst).elim .live .loan) := by
  cases a <;> cases b <;> rfl

/-- The mathematical operand and result values at any reachable, typed
    binary instruction. This includes each packed instruction. The
    machine performs the write and satisfies the next annotation. -/
theorem reachable_binary (typed : Typing.WellTyped p root notes) (atSite : AtIntegerFrame p root notes f)
    (site : f.proc.code[f.pc]? = some (.step (.bin op dst lhs rhs) yes no)) :
    ∃ a b, readArg f.slots lhs = .ok a ∧ readArg f.slots rhs = .ok b ∧
      let value := meaning op a.toNat b.toNat
      let next := successor f dst yes value
      advance p policy f stack mem = .ok (.next next stack mem) ∧
        (∃ v, next.slots[dst]? = some (some (.word v)) ∧ v.toNat = value) ∧
        AtIntegerFrame p root notes next := by
  obtain ⟨s, aligned, operands, reads, flow⟩ :=
    AtFrame.instruction typed atSite site IntegerFrame.weaken
  have arg {x} := aligned.read_arg (arg := x) rfl operands reads
  obtain ⟨a, left⟩ := arg (x := lhs) (by
    rintro i rfl
    cases rhs with
    | lit _ => exact .head _
    | reg _ => exact .tail _ (.head _))
  obtain ⟨b, right⟩ := arg (x := rhs) (by rintro i rfl; cases lhs <;> exact .head _)
  refine ⟨a, b, left, right, advance_binary f site left right, ?_, flow .success ?_⟩
  · apply stored_binary
    rw [aligned.1]
    exact destination operands
  · change IntegerFrame _ (Typing.result _ _ _ true) _
    rw [update_binary]
    exact aligned.put_word operands.1 _

/-- At a site whose incoming frame has the physical representation
    supplied by a typed prefix, both word operands are available.
    The slot at the successor holds their exact mathematical result.
    This includes each lane operation and reduction. -/
theorem physical_binary (typed : Typing.WellTyped p root notes) (atSite : AtPhysicalFrame p root notes f)
    (site : f.proc.code[f.pc]? = some (.step (.bin op dst lhs rhs) yes no)) :
    ∃ a b, readArg f.slots lhs = .ok a ∧ readArg f.slots rhs = .ok b ∧
      let value := meaning op a.toNat b.toNat
      let next := successor f dst yes value
      advance p policy f stack mem = .ok (.next next stack mem) ∧
        (∃ v, next.slots[dst]? = some (some (.word v)) ∧ v.toNat = value) ∧
        AtPhysicalFrame p root notes next := by
  obtain ⟨s, aligned, types, reads, flow⟩ :=
    AtFrame.instruction typed atSite site Typed.Realizes.weaken
  have ready := Typed.wordArgs types reads rfl
  operand_facts at ready
  let matched := (aligned.retire (.bin op dst lhs rhs)).facts (args := #[])
  obtain ⟨a, left⟩ := matched.word ready.2
  obtain ⟨b, right⟩ := matched.word ready.1
  refine ⟨a, b, left, right, advance_binary f site left right, ?_, flow .success ?_⟩
  · apply stored_binary
    rw [aligned.size, aligned.width]
    exact destination types
  · let g := Typing.env p f.proc.decl notes.plan
    have dstTy : g.ty dst = .word := types.1
    change Typed.Realizes g (Typing.result g s.frame _ true) _
    rw [update_binary]
    apply aligned.write
    · cases g.roots dst <;> rfl
    · rw [dstTy]
      exact .word

end Word
end ViveProofs.Arithmetic
