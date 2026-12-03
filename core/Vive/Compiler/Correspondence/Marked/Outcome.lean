-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Order

/-!
# The propagated error

An ordinary acquisition refusal starts with its checked payload.
For each pending owner in order, check the selected terminal reply.
A malformed word or an earlier trap takes the trap continuation.
A valid refusal from a `replace` terminal becomes the carried error.
All other well-formed replies leave that error intact.
-/

namespace Vive.Compiler.Correspondence.Marked
open Core Reference

def Domain.Contains (d : Domain) (word : UInt64) : Prop := d.lower ≤ d.ordered word ∧ d.ordered word ≤ d.upper
instance (d : Domain) (word : UInt64) : Decidable (d.Contains word) := by
  unfold Domain.Contains
  infer_instance

theorem Domain.signed_range {lower upper : Int} (word : UInt64) (lo : SignedWord.fits lower) (hi : SignedWord.fits upper) :
    (Domain.integer lower upper).Contains word ↔ lower ≤ SignedWord.integer word ∧ SignedWord.integer word ≤ upper :=
  SignedWord.in_range word lo hi

theorem Accepts.when (seen : Accepts env ok slots (.test t next) calls) (value : t.value env = some b) :
    Accepts env ok slots (next b) calls := by
  cases seen with
  | test ans rest => cases Option.some.inj (value.symm.trans ans); exact rest

private theorem upperCheck (value : Atom.value env v = some (.word w))
    (seen : Accepts env ok out
      (if hi = UInt64.ofNat (2^64 - 1) then yes
       else .test ⟨.le, v, .literal hi⟩ fun b => if b then yes else no) trace) :
    Accepts env ok out (if w ≤ hi then yes else no) trace := by
  by_cases high : hi = UInt64.ofNat (2^64 - 1)
  · rw [if_pos high] at seen
    have bound : w ≤ hi := by
      rw [high, UInt64.le_iff_toNat_le]
      change w.toNat ≤ 2^64 - 1
      have := UInt64.toNat_lt w
      omega
    simpa [bound] using seen
  · rw [if_neg high] at seen
    have found := seen.when (b := decide (w ≤ hi)) (by simp [Test.value, Atom.word?, Atom.value, value, IR.Cmp.eval])
    simpa using found

theorem Accepts.inside (value : Atom.value env v = some (.word w))
    (seen : Accepts env ok out (Domain.guard d v y n) trace) :
    Accepts env ok out (if d.Contains w then y else n) trace := by
  unfold Domain.guard Domain.select at seen
  dsimp only at seen
  have value := d.operand_value value
  by_cases low : d.lower = 0
  · rw [if_pos low] at seen
    have here : d.lower ≤ d.ordered w := by rw [low, UInt64.le_iff_toNat_le]; exact Nat.zero_le _
    simpa [Domain.Contains, here] using upperCheck value seen
  · rw [if_neg low] at seen
    have found := seen.when (b := decide (d.lower ≤ d.ordered w))
      (by simp [Test.value, Atom.word?, Atom.value, value, IR.Cmp.eval])
    by_cases within : d.lower ≤ d.ordered w
    · simp only [within, decide_true, if_true] at found
      simpa [Domain.Contains, within] using upperCheck value found
    · simpa [Domain.Contains, within] using found

def Payload.get (r : Exchange) : Payload → Option Value
  | .slot i => r.returned[i]!
  | .singleton w => some (.word w)

theorem Payload.get_atom (a : Payload) (hit : env.calls[i]? = some r) :
    (a.atom i).value env = a.get r := by
  cases a <;> simp [atom, get, Atom.value, hit]

def Scalar.Readable (s : Scalar) (reply : Exchange) : Prop := ∃ v, s.payload.get reply = some (.word v)

/-- Reject an active out-of-domain word. -/
def Scalar.decode (s : Scalar) (reply : Exchange) : Option UInt64 := do
  let .word value ← s.payload.get reply | none
  if s.bounds.Contains value then some value else none

def ReadableReplies (pending : List Held) (replies : List Exchange) :=
  ∀ x ∈ pending.zip replies, (x.1.finish.output x.2.ok).Readable x.2

/-- None is a modeled Surface trap. A Result error retains its word,
including when the word is zero. -/
def nextError (current : Option UInt64) (reply : Held × Exchange) : Option UInt64 := do
  let primary ← current
  let (d, r) := reply
  let terminal ← (d.finish.output r.ok).decode r
  return choose d.policy r.ok primary terminal

def carried (pending : List Held) (replies : List Exchange) (initial : Option UInt64) :=
  (pending.zip replies).foldl nextError initial

def Published (ports : Ports) (ok : Bool) (out : Slots) : Option UInt64 → Prop
  | none => ok = false
  | some value => ok = true ∧ out[ports.tag]! = some (.word 1) ∧ out[ports.payload]! = some (.word value)

inductive HasError (env : Tape) : Failure Atom → Option UInt64 → Prop where
  | trap : HasError env .trap none
  | error (value : Atom.value env v = some (.word w)) : HasError env (.error v) (some w)

private theorem choice_value (primary : Atom.value env prior = some (.word p))
    (terminal : Atom.value env val = some (.word v)) :
    (choose policy_ bit prior val).value env = some (.word (choose policy_ bit p v)) := by
  cases policy_ <;> cases bit <;> assumption

private theorem publication (seen : Accepts env ok out (Failure.publish ports mode) calls)
    (expected : HasError env mode result) : Published ports ok out result := by
  cases expected with
  | trap => cases seen; rfl
  | error value =>
    cases seen with
    | returns written =>
      simp only [Ports.outputs, Fits, List.forall_mem_cons] at written
      exact ⟨rfl, written.1, written.2.1.trans value⟩

theorem publishes (seen : Accepts env ok out (settle ports i duties mode) calls)
    (tape : env.calls.drop i = calls) (failure_ : HasError env mode initial)
    (readable : ReadableReplies (duties.map (·.held env)) calls) :
    Published ports ok out (carried (duties.map (·.held env)) calls initial) := by
  induction duties generalizing i calls mode initial with
  | nil => exact publication seen failure_
  | cons d ds ih =>
    cases calls with
    | nil => cases seen
    | cons r rs =>
      obtain ⟨_, _, tail⟩ := seen.call_cons
      have loc : env.calls[i]? = some r := by simpa using congrArg List.head? tape
      have rest : env.calls.drop (i+1) = rs := by simpa using congrArg List.tail tape
      obtain ⟨first, reads⟩ := List.forall_mem_cons.mp readable
      let s := d.finish.output r.ok
      obtain ⟨word, raw⟩ : s.Readable r := first
      have value := (s.payload.get_atom loc).trans raw
      change Published ports ok out (carried (ds.map (·.held env)) rs (nextError initial (d.held env, r)))
      cases failure_ with
      | trap => exact ih tail rest .trap reads
      | @error prior primary valid =>
        have chosen := Accepts.inside value tail
        by_cases legal : s.bounds.Contains word
        · rw [if_pos legal] at chosen
          have next : nextError (some primary) (d.held env, r) = some (choose d.policy r.ok primary word) := by
            simp [nextError, Duty.held, Scalar.decode, raw, s, legal]
          rw [next]
          exact ih chosen rest (.error (choice_value valid value)) reads
        · rw [if_neg legal] at chosen
          have next : nextError (some primary) (d.held env, r) = none := by
            simp [nextError, Duty.held, Scalar.decode, raw, s, legal]
          rw [next]
          exact ih chosen rest .trap reads

theorem Accepts.propagates (seen : Accepts env ok out (Acquire.refused a ports i duties) calls)
    (tape : env.calls.drop i = refusal :: calls) (primary : a.error.Readable refusal)
    (readable : ReadableReplies (duties.map (·.held env)) calls) :
    Published ports ok out (carried (duties.map (·.held env)) calls (a.error.decode refusal)) := by
  have loc : env.calls[i]? = some refusal := by simpa using congrArg List.head? tape
  have rest : env.calls.drop (i+1) = calls := by simpa using congrArg List.tail tape
  obtain ⟨w, raw⟩ := primary
  have value := (a.error.payload.get_atom loc).trans raw
  have chosen := Accepts.inside value seen
  by_cases legal : a.error.bounds.Contains w
  · rw [if_pos legal] at chosen
    have next : a.error.decode refusal = some w := by simp [Scalar.decode, raw, legal]
    rw [next]
    exact publishes chosen rest (.error value) readable
  · rw [if_neg legal] at chosen
    have next : a.error.decode refusal = none := by simp [Scalar.decode, raw, legal]
    rw [next]
    exact publishes chosen rest .trap readable

/-- The word published after a partial acquisition is the policy fold over
the active replies in LIFO order, including a modeled trap on invalid
payloads. Readability assumes each declared active word exists. The
theorem makes no assumption about its numeric range. -/
theorem Certificate.partialOutcome (cert : Certificate source q) (count : args.size = q.decl.args.length)
    (run : History p runPolicy oracle q 0 (entrySlots q args) m h (before ++ refusal :: tail) ok out n k)
    (failed : cert.plan.scopes[before.length]? = some s) (earlier : Succeeded before) (no : refusal.ok = false)
    (primary : s.error.Readable refusal) (payloads : ReadableReplies (acquired cert.plan.scopes before).reverse tail) :
    Published cert.plan.ports ok out (carried (acquired cert.plan.scopes before).reverse tail (s.error.decode refusal)) := by
  obtain ⟨_, _, stack, items, done⟩ := cert.firstFailure count run failed earlier no
  rw [← items] at payloads ⊢
  exact done.propagates (by simp) primary payloads

end Vive.Compiler.Correspondence.Marked
