-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Reference
import Vive.Core.Typing.Frame
import Vive.Core.Typing.Operands

/-!
# VC-001 · Typed integer instructions

Core types distinguish the declared interval of a slot from its storage
width. Assignment requires an operand within the interval. Other integer
instructions may also take literals from the full input representation.
`typed_integer` derives the operand and destination contracts from the
actual static rules and preserves the slot invariant on either exit.
-/

namespace ViveProofs.Arithmetic
open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine

/-- Each declared integer domain fits its storage. At an occupied integer
    slot the reference frame stores a value from the declared interval. -/
def IntegerFrame (g : Typing.Env) (held : Typing.Frame) (slots : Slots) : Prop :=
  slots.size = g.slots.size ∧
    ∀ i d, i < g.slots.size → (g.ty i).intDomain? = some d →
      Representable d ∧ (Typing.Holds held i true →
        ∃ n, d.contains n ∧ slots[i]? = some (some (integerValue d (intWord n))))

/-- The data and right operand in the incoming frame. A count
    retains all 64 encoded bits, as in `shift_eval`. -/
structure IntegerInputs (slots : Slots) (op : IntOp) (lhs rhs : Arg) (a b : Int) : Prop where
  valid : Representable op.dst
  ha : InRange op.src a
  hb : InRange op.rightRep b
  left : readInteger slots lhs = .ok (intWord a)
  right : readInteger slots rhs = .ok (intWord b)
  assignment : op.fn == .set → op.dst.contains a
  same : op.fn.checked → op.fn ≠ .cast → op.src = op.dst.rep

private theorem read_operand (aligned : IntegerFrame g held slots) (domain : ty.intDomain? = some d)
    (arg : Arg) (assign : Bool) (live : ∀ i, arg = .reg i → Typing.Holds held i true)
    (typed : match arg with
      | .reg i => i < g.slots.size ∧ g.ty i = ty
      | .lit w => intWord (d.rep.decode w) = w ∧ (assign → d.contains (d.rep.decode w))) :
    ∃ n, InRange d.rep n ∧ readInteger slots arg = .ok (intWord n) ∧ (assign → d.contains n) := by
  cases arg with
  | reg i =>
    obtain ⟨bound, rfl⟩ := typed
    obtain ⟨valid, has⟩ := aligned.2 i d bound domain
    obtain ⟨n, contained, stored⟩ := has (live i rfl)
    have range := range_of_contains valid contained
    exact ⟨n, range, read_stored range stored, fun _ => contained⟩
  | lit w =>
    refine ⟨d.rep.decode w, ?_, ?_, typed.2⟩
    · rw [decode_eq]
      exact represent_range ..
    · rw [typed.1]
      rfl

theorem count_word (w : UInt64) : InRange IntDomain.word.rep w.toNat ∧ intWord w.toNat = w := by
  have limit := w.toNat_lt
  refine ⟨?_, UInt64.toNat_inj.mp ?_⟩
  · change 0 ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ 2^64-1
    omega
  rw [encode_nat]
  omega

private theorem read_count (aligned : IntegerFrame g held slots) (typed : g.countArg arg)
    (live : ∀ i, arg = .reg i → Typing.Holds held i true) :
    ∃ b, InRange IntDomain.word.rep b ∧ readInteger slots arg = .ok (intWord b) := by
  have got : ∃ w, readInteger slots arg = .ok w := by
    cases arg with
    | lit w => exact ⟨w,rfl⟩
    | reg i =>
      obtain ⟨d,domain⟩ := Option.isSome_iff_exists.mp typed.2
      obtain ⟨n,_,read,_⟩ := read_operand aligned domain (.reg i) false live ⟨typed.1,rfl⟩
      exact ⟨_,read⟩
  obtain ⟨w,read⟩ := got
  exact ⟨w.toNat,(count_word w).1,by rw [(count_word w).2]; exact read⟩

private theorem destination (typed : Typing.HasOperands g (.scalar dst (.integer op a b))) :
    dst < g.slots.size := by
  apply typed.2.1 (.write,dst)
  cases a <;> cases b <;> exact List.mem_singleton_self _

private theorem read_slots (reads : Typing.Reads g held (.scalar dst (.integer op a b))) :
    (∀ i, a = .reg i → Typing.Holds held i true) ∧
      (∀ i, b = .reg i → Typing.Holds held i true) := by
  constructor
  · rintro i rfl
    apply reads.1
    cases b with
    | lit _ => exact .head _
    | reg _ => exact .tail _ (.head _)
  · rintro i rfl
    apply reads.1
    cases a <;> exact .head _

/-- Only casts, bit casts and comparisons select their source type
    independently of the destination. -/
theorem typed_rep (typed : Typing.HasOperands g (.scalar dst (.integer op a b))) :
    op.fn = .cast ∨ op.fn == .bits ∨ op.fn.compares ∨ op.src = op.dst.rep := by
  obtain ⟨target, _, ty, source, d, domain, src, _⟩ := typed.1
  cases fn : op.fn <;> simp +decide
  all_goals
    rw [fn] at source target
    change some (g.ty dst) = some ty at source
    change (g.ty dst).intDomain? = some op.dst at target
    rw [Option.some.inj source, domain] at target
    rw [← Option.some.inj target, src]

/-- Checked arithmetic uses the data representation for the
    destination. A cast carries its own source representation. -/
theorem typed_same (typed : Typing.HasOperands g (.scalar dst (.integer op a b)))
    (checked : op.fn.checked) (notCast : op.fn ≠ .cast) : op.src = op.dst.rep := by
  have rep := typed_rep typed
  cases fn : op.fn <;> simp +decide [fn] at checked notCast rep <;> exact rep

theorem typed_inputs (typed : Typing.HasOperands g (.scalar dst (.integer op lhs rhs)))
    (reads : Typing.Reads g held (.scalar dst (.integer op lhs rhs)))
    (aligned : IntegerFrame g held slots) :
    ∃ a b, IntegerInputs slots op lhs rhs a b := by
  obtain ⟨leftLive, rightLive⟩ := read_slots reads
  obtain ⟨target, _, ty, source, d, domain, src, left, right⟩ := typed.1
  have valid : Representable op.dst := by
    split at target
    · rw [target.2]
      unfold Representable
      decide
    · exact (aligned.2 _ _ (destination typed) target).1
  obtain ⟨a, ha, readLeft, assign⟩ :=
    read_operand aligned domain lhs (op.fn == .set) leftLive (by cases lhs <;> exact left)
  have assignment (h : op.fn == .set) : op.dst.contains a := by
    have same : op.fn = .set := by cases eq : op.fn <;> simp +decide [eq] at h ⊢
    rw [same] at source target
    change some (g.ty dst) = some ty at source
    change (g.ty dst).intDomain? = some op.dst at target
    rw [Option.some.inj source, domain] at target
    rw [← Option.some.inj target]
    exact assign h
  rw [src] at ha
  rcases right with ⟨_, rfl⟩ | ⟨_, right⟩
  · have zero : InRange op.rightRep 0 := by
      obtain ⟨signed, width⟩ := op.rightRep
      cases signed <;> cases width <;> decide
    exact ⟨a, 0, valid, ha, zero, readLeft, rfl, assignment, typed_same typed⟩
  · unfold Typing.Env.rightArg at right
    by_cases count : op.fn.shifts
    · rw [if_pos count] at right
      obtain ⟨b,hb,v⟩ := read_count aligned right rightLive
      exact ⟨a,b,valid,ha,by simpa [IntOp.rightRep,count] using hb,readLeft,v,assignment,typed_same typed⟩
    rw [if_neg count] at right
    obtain ⟨b,hb,v,_⟩ := read_operand aligned domain rhs false rightLive (by cases rhs <;> exact right)
    exact ⟨a,b,valid,ha,by simpa [IntOp.rightRep,count,src] using hb,readLeft,v,assignment,typed_same typed⟩

private theorem update_integer (g : Typing.Env) (held : Typing.Frame) (dst : Nat)
    (op : IntOp) (a b : Arg) :
    Typing.result g held (.scalar dst (.integer op a b)) true =
      held.setIfInBounds dst ((g.roots dst).elim .live .loan) := by
  cases a <;> cases b <;> rfl

/-- Updating one slot preserves the integer contracts when the new value
    satisfies the destination's declared interval and carrier. -/
theorem IntegerFrame.put (aligned : IntegerFrame g held slots)
    (shape : ∀ d, (g.ty dst).intDomain? = some d →
      ∃ n, d.contains n ∧ value = integerValue d (intWord n)) :
    IntegerFrame g (held.setIfInBounds dst state) (slots.set! dst (some value)) := by
  rw [Array.set!_eq_setIfInBounds]
  refine ⟨by simp [aligned.1], fun i d bound domain => ?_⟩
  obtain ⟨valid, prev⟩ := aligned.2 i d bound domain
  refine ⟨valid, ?_⟩
  by_cases changed : dst = i
  · subst i
    obtain ⟨n, contains, rfl⟩ := shape d domain
    exact fun _ => ⟨n, contains, by simp [aligned.1, bound]⟩
  · simpa [Typing.Holds, Array.getElem?_setIfInBounds_ne changed] using prev

private theorem write_frame (aligned : IntegerFrame g held slots)
    (typed : Typing.HasOperands g (.scalar dst (.integer op a b)))
    (contained : op.dst.contains n) :
    IntegerFrame g (Typing.result g held (.scalar dst (.integer op a b)) true)
      (slots.set! dst (some (integerValue op.dst (intWord n)))) := by
  rw [update_integer]
  apply aligned.put
  intro d domain
  have target := typed.1.1
  split at target
  · simp [target.1, Ty.intDomain?] at domain
  · have same := Option.some.inj (domain.symm.trans target)
    subst d
    exact ⟨n, contained, rfl⟩

/-- A typed integer instruction takes the edge selected by its mathematical
    result and preserves all integer slot contracts required on that edge. -/
theorem typed_integer (f : Frame)
    (site : f.proc.code[f.pc]? = some (.step (.scalar dst (.integer op lhs rhs)) yes no))
    (operands : Typing.HasOperands g (.scalar dst (.integer op lhs rhs)))
    (reads : Typing.Reads g held (.scalar dst (.integer op lhs rhs)))
    (aligned : IntegerFrame g held f.slots) :
    ∃ a b, IntegerInputs f.slots op lhs rhs a b ∧
      let value := meaning op a b
      let next := successor f op.dst dst yes no value
      advance p policy f stack mem = .ok (.next next stack mem) ∧
        (∀ n, value = some n → op.dst.contains n) ∧
        IntegerFrame g (Typing.result g held (.scalar dst (.integer op lhs rhs)) value.isSome) next.slots := by
  obtain ⟨a, b, inputs⟩ := typed_inputs operands reads aligned
  have contains n := meaning_contains (n := n) (b := b) inputs.valid operands.1.2.1 inputs.assignment
  refine ⟨a, b, inputs, advance_integer f site inputs.valid inputs.ha inputs.hb inputs.left inputs.right,
    contains, ?_⟩
  cases value : meaning op a b with
  | none => exact aligned
  | some n => exact write_frame aligned operands (contains n value)

end ViveProofs.Arithmetic
