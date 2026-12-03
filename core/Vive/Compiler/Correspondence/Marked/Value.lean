-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.History
import Vive.Compiler.Correspondence.Equality

/-!
# Tracking exact values through a call history

An atom names a caller input, a particular reply slot, or a literal.
These names survive register moves. The one-payload alternatives in a
split Result wrap and unwrap the same atom. Comparing atoms checks the
origin even when two providers happen to return equal values.
-/

namespace Vive.Compiler.Correspondence.Marked
open Core Reference

structure Tape where
  initial : Slots
  calls : List Exchange

inductive Atom where
  | vacant
  | input (slot : Nat)
  | reply (index slot : Nat)
  | literal (word : UInt64)
  | binary (op : IR.Bin) (lhs rhs : Atom)
  | division (remainder : Bool) (lhs rhs : Atom)
  | alternative (tag : UInt64) (payload : Atom)
  | emptyRecord
  | consField (head tail : Atom)
  | field (record_ : Atom) (index : Nat)
  | element (slice_ index : Atom)
  | deref (view : Atom)
  | reference (parent : Atom)
  | length (parent : Atom)
  | window (parent first count : Atom)
  | present (value : Atom)
  deriving Inhabited, Repr, DecidableEq

def Atom.value (env : Tape) : Atom → Option Value
  | .vacant => none
  | .input i => env.initial[i]!
  | .reply n i => env.calls[n]?.bind fun reply => reply.returned[i]!
  | .literal w => some (.word w)
  | .binary op lhs rhs => do
    let .word a ← lhs.value env | none
    let .word b ← rhs.value env | none
    return .word (op.eval a b)
  | .division rem lhs rhs => do
    let .word a ← lhs.value env | none
    let .word b ← rhs.value env | none
    if b == 0 then none else some (.word (if rem then a % b else a / b))
  | .alternative tag payload => (payload.value env).map fun v => .record [.word tag, v]
  | .emptyRecord => some (.record [])
  | .consField head tail => do
    let v ← head.value env
    let .record fields ← tail.value env | none
    return .record (v :: fields)
  | .field parent i => do
    let .record fields ← parent.value env | none
    fields[i]?
  | .element parent index => do
    let .slice cells first stop ← parent.value env | none
    let .word i ← index.value env | none
    if first + i.toNat ≥ stop then none else some cells[first + i.toNat]!
  | .deref view => do
    let .reference v ← view.value env | none
    return v
  | .reference parent => (parent.value env).map Value.reference
  | .length parent => (readLength #[parent.value env] 0).toOption.map fun v => .word v.toUInt64
  | .window parent first count => do
    let .byteView view ← parent.value env | none
    let .word start ← first.value env | none
    let .word size ← count.value env | none
    return .byteView (← view.window start.toNat size.toNat)
  | .present a => some (.word (if (a.value env).isSome then 1 else 0))

def Atom.word? (env : Tape) (a : Atom) : Option UInt64 :=
  match a.value env with
  | some (.word w) => some w
  | _ => none

abbrev Registers := Array Atom

def Atom.apply (op : IR.Bin) (lhs rhs : Atom) : Atom :=
  match lhs, rhs with
  | .literal a, .literal b => .literal (op.eval a b)
  | _, _ => Atom.binary op lhs rhs

theorem Atom.apply_value (op : IR.Bin) (lhs rhs : Atom) (env : Tape) :
    (Atom.apply op lhs rhs).value env = (Atom.binary op lhs rhs).value env := by
  unfold apply
  split <;> rfl

theorem Atom.binary_value (left : Atom.value env x = some (.word a)) (right : Atom.value env y = some (.word b)) :
    (Atom.apply op x y).value env = some (.word (op.eval a b)) := by
  simp [apply_value, value, left, right]

structure Agrees (env : Tape) (regs : Registers) (slots : Slots) : Prop where
  size : regs.size = slots.size
  value : ∀ (i : Nat), (regs[i]!).value env = slots[i]!

def Registers.start (size : Nat) : Registers := (Array.range size).map Atom.input

theorem Agrees.start (env : Tape) : Agrees env (Registers.start env.initial.size) env.initial := by
  refine ⟨by simp [Registers.start], fun i => ?_⟩
  unfold Registers.start
  by_cases h : i < env.initial.size
  · rw [getElem!_pos _ i (by simp [h])]
    simp [Atom.value]
  · have out : ¬ i < ((Array.range env.initial.size).map Atom.input).size := by simpa using h
    rw [getElem!_neg _ i out, getElem!_neg _ i h]
    rfl

theorem Agrees.put (h : Agrees env regs slots) (same : Atom.value env atom = v) (dst : Nat) :
    Agrees env (regs.set! dst atom) (slots.set! dst v) := by
  refine ⟨by simpa using h.size, fun i => ?_⟩
  by_cases eq : dst = i
  · subst dst
    by_cases inside : i < slots.size
    · have fits : i < regs.size := by rwa [h.size]
      simpa [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, inside, fits, Array.set!_eq_setIfInBounds] using same
    · have past : ¬ i < regs.size := by rwa [h.size]
      simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, inside, past, Array.set!_eq_setIfInBounds]
      rfl
  · simpa [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, eq] using h.value i

theorem Agrees.clear (h : Agrees env regs slots) (dst : Nat) :
    Agrees env (regs.set! dst .vacant) (slots.set! dst none) := h.put rfl dst

theorem Agrees.live (h : Agrees env regs slots) (held : liveAt slots i = .ok v) :
    (regs[i]!).value env = some v := by
  rw [h.value]
  unfold liveAt at held
  cases found : slots[i]? <;> simp [found, throw] at held
  rename_i entry
  cases entry <;> simp at held
  simpa [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, found] using held

def Registers.read (s : Registers) : Arg → Atom
  | .lit w => .literal w
  | .reg i => s[i]!

theorem Agrees.read (h : Agrees env regs slots) (got : readArg slots arg = .ok w) :
    (regs.read arg).value env = some (.word w) := by
  cases arg with
  | lit _ => cases got; rfl
  | reg i =>
    obtain ⟨v, held, written⟩ := Result.bind_ok got
    cases v <;> simp [throw, pure, Except.pure] at written
    subst w
    exact h.live held

def Registers.actuals (regs : Registers) (args : List Nat) : Registers :=
  (args.map fun i => regs[i]!).toArray

theorem Agrees.actuals (h : Agrees env regs slots) (args : List Nat) :
    Agrees env (regs.actuals args) (args.map fun i => slots[i]!).toArray := by
  refine ⟨by simp [Registers.actuals], fun i => ?_⟩
  by_cases hit : i < args.length
  · simpa [Registers.actuals, hit] using h.value args[i]
  · rw [getElem!_neg _ i (by simp [Registers.actuals, hit]), getElem!_neg _ i (by simp [hit])]
    rfl

def Registers.moved (regs : Registers) (args : List Nat) :=
  args.foldl (fun r slot => r.set! slot .vacant) regs

theorem Agrees.moved (h : Agrees env regs slots) (args : List Nat) :
    Agrees env (regs.moved args) (moveArgs slots args) := by
  induction args generalizing regs slots with
  | nil => exact h
  | cons slot _ ih => exact ih (h.clear slot)

private def sourceOf (ins : Registers) (index : Nat) (copy : Nat → Bool) (formal : Nat) :=
  if copy formal then ins[formal]! else Atom.reply index formal

def Registers.resume (regs : Registers) (args : List Nat) (index : Nat) (copy : Nat → Bool) : Registers :=
  let value := sourceOf (regs.actuals args) index copy
  args.zipIdx.foldl (fun r (slot,formal) => r.set! slot (value formal)) (regs.moved args)

theorem Agrees.resume (h : Agrees env regs slots) (hit : env.calls[idx]? = some reply) (args : List Nat)
    (copy : Nat → Bool) (same : ∀ j, copy j → reply.returned[j]! = (args.map fun slot => slots[slot]!).toArray[j]!) :
    Agrees env (regs.resume args idx copy) (restoreArgs (moveArgs slots args) args reply.returned) := by
  let value := sourceOf (regs.actuals args) idx copy
  have got (i : Nat) : (value i).value env = reply.returned[i]! := by
    unfold value sourceOf
    split
    · rename_i saved
      rw [same i saved]
      exact (h.actuals args).value i
    · simp [Atom.value, hit]
  have restore (pairs : List (Nat × Nat)) : ∀ {a b}, Agrees env a b →
      Agrees env (pairs.foldl (fun r (slot, formal) => r.set! slot (value formal)) a)
        (pairs.foldl (fun s (slot, formal) => s.set! slot reply.returned[formal]!) b) := by
    induction pairs with
    | nil => exact fun kept => kept
    | cons pair _ ih =>
      obtain ⟨slot, formal⟩ := pair
      exact fun kept => ih (kept.put (got formal) slot)
  exact restore _ (h.moved args)

structure Test where
  cmp : IR.Cmp
  lhs : Atom
  rhs : Atom
  deriving Repr, DecidableEq

def Test.value (test : Test) (env : Tape) : Option Bool := do
  return test.cmp.eval (← test.lhs.word? env) (← test.rhs.word? env)

theorem Agrees.cmp (h : Agrees env regs slots)
    (ran : runOp policy slots m (.cmp fn a b) = .ok out) :
    (Test.mk fn (regs.read a) (regs.read b)).value env = some out.ok ∧ out.slots = slots := by
  obtain ⟨x, xRead, rest⟩ := Result.bind_ok ran
  obtain ⟨y, yRead, done⟩ := Result.bind_ok rest
  cases done
  simp [Test.value, Atom.word?, h.read xRead, h.read yRead]

end Vive.Compiler.Correspondence.Marked
