-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Reader

/-!
# Identity and order of finalized owners

The source stack can be read directly from actual successful calls.
A held value is the declared owner slot of one successful reply. Its
finalizer and policy come from the corresponding lexical binding.
`Finalized` pairs each held value with one actual call to that terminal.
-/

namespace Vive.Compiler.Correspondence.Marked
open Core Reference
open Vive.Surface.Ownership (FailurePolicy)

structure Held where
  owner : Option Value
  finish : Finalizer
  policy : FailurePolicy

def Duty.held (d : Duty) (env : Tape) : Held :=
  ⟨d.owner.value env, d.finish, d.policy⟩

def Acquire.held (a : Acquire) (reply : Exchange) : Held :=
  ⟨reply.returned[a.output]!, a.finish, a.policy⟩

def acquired (scopes : List Acquire) (replies : List Exchange) : List Held :=
  (scopes.zip replies).map fun (a, r) => a.held r

inductive Finalized : List Held → List Exchange → Prop where
  | nil : Finalized [] []
  | cons (target : r.name = d.finish.name) (same : r.args[d.finish.input]! = d.owner)
      (rest : Finalized ds rs) : Finalized (d :: ds) (r :: rs)

theorem Finalized.length (order : Finalized owners calls) : calls.length = owners.length := by
  induction order <;> simp [*]

theorem Finalized.sends {i : Nat} (order : Finalized owners calls) (located : owners[i]? = some held) :
    ∃ r, calls[i]? = some r ∧ r.name = held.finish.name ∧ r.args[held.finish.input]! = held.owner := by
  induction order generalizing i with
  | nil => simp at located
  | cons target same _ ih =>
    cases i with
    | zero => cases located; exact ⟨_, rfl, target, same⟩
    | succ n => exact ih located

theorem Accepts.choice (seen : Accepts env ok slots (.test t fun b => if b then yes else no) trace) :
    Accepts env ok slots yes trace ∨ Accepts env ok slots no trace := by
  cases seen with
  | test value rest =>
    rename_i answer
    cases answer
    · exact .inr rest
    · exact .inl rest

theorem Accepts.guard (seen : Accepts env ok slots (Domain.guard bounds payload yes no) trace) :
    Accepts env ok slots yes trace ∨ Accepts env ok slots no trace := by
  unfold Domain.guard Domain.select at seen
  by_cases low : bounds.lower = 0 <;> by_cases hi : bounds.upper = UInt64.ofNat (2^64 - 1)
  · simp only [low, hi, if_true] at seen
    exact .inl seen
  · simp only [low, hi, if_true, if_false] at seen
    exact seen.choice
  · simp only [low, hi, if_true, if_false] at seen
    exact seen.choice
  · simp only [low, hi, if_false] at seen
    exact seen.choice.elim choice Or.inr

/-- For either a well-formed or a malformed error, cleanup calls the
specified finalizer once for each pending owner, in order. -/
theorem Accepts.finalized (seen : Accepts env ok out (settle ports index pending mode) trace) :
    Finalized (pending.map (·.held env)) trace := by
  induction pending generalizing index mode trace with
  | nil => cases mode <;> cases seen <;> exact .nil
  | cons d ds ih =>
    cases seen with
    | call target args tail =>
      refine .cons target (args _ (List.mem_cons_self ..)) ?_
      cases mode with
      | trap => exact ih tail
      | error _ =>
        rcases tail.guard with good | bad
        · exact ih good
        · exact ih bad

theorem Accepts.refused (seen : Accepts env ok out (Acquire.refused a ports index pending) trace) :
    Finalized (pending.map (·.held env)) trace := by
  rcases seen.guard with valid | malformed
  · exact valid.finalized
  · exact malformed.finalized

/-- A member of the written acquisition prefix invoked with its authored values. -/
def Requested (env : Tape) (a : Acquire) (reply : Exchange) :=
  reply.name = a.name ∧ Fits env a.inputs reply.args

def Succeeded (rs : List Exchange) := ∀ r ∈ rs, r.ok = true

theorem Accepts.call_cons (seen : Accepts env ok out (.call name inputs next) (r :: rs)) :
    r.name = name ∧ Fits env inputs r.args ∧ Accepts env ok out (next r.ok) rs := by
  cases seen with
  | call target args tail => exact ⟨target, args, tail⟩

theorem Accepts.prefix (in_ : Accepts env ok out (acquire ports index pending scopes body)
      (before ++ refusal :: tail))
    (tape : env.calls.drop index = before ++ refusal :: tail)
    (failed : scopes[before.length]? = some a) (earlier : Succeeded before) (no : refusal.ok = false) :
    (∀ b ∈ scopes.zip before, Requested env b.1 b.2) ∧ Requested env a refusal ∧
    ∃ stack : List Duty, stack.map (·.held env) = (acquired scopes before).reverse ++ pending.map (·.held env) ∧
      env.calls.drop (index + before.length) = refusal :: tail ∧
      Accepts env ok out (a.refused ports (index + before.length) stack) tail := by
  induction before generalizing scopes index pending with
  | nil =>
    cases scopes with
    | nil => contradiction
    | cons head rest =>
      cases failed
      obtain ⟨name, args, accepted⟩ := in_.call_cons
      exact ⟨by simp, ⟨name, args⟩, pending, by simp [acquired], tape, by simpa [no] using accepted⟩
  | cons first before ih =>
    cases scopes with
    | nil => simp at failed
    | cons head others =>
      obtain ⟨name, args, accepted⟩ := in_.call_cons
      obtain ⟨yes, passed⟩ := List.forall_mem_cons.mp earlier
      simp only [yes, if_true] at accepted
      have hit : env.calls[index]? = some first := by simpa using congrArg List.head? tape
      have remain : env.calls.drop (index+1) = before ++ refusal :: tail := by simpa using congrArg List.tail tape
      obtain ⟨bound, actual, stack, same, rest, done⟩ := ih accepted remain failed passed
      have cursor : index+1+before.length = index+(first::before).length := by simp; omega
      rw [cursor] at rest done
      refine ⟨List.forall_mem_cons.mpr ⟨⟨name, args⟩, bound⟩, actual, stack, ?_, rest, done⟩
      simpa [acquired, Acquire.duty, Duty.held, Atom.value, hit, Acquire.held, List.append_assoc] using same

private theorem guards_opened (bounds : List (Domain × Nat))
    (seen : Accepts env ok out
      (bounds.foldr (fun (d, i) body => d.guard (.input i) body (.returns false [])) plan) trace)
    (started : trace ≠ []) : Accepts env ok out plan trace := by
  induction bounds with
  | nil => exact seen
  | cons x _ ih =>
    obtain ⟨d, i⟩ := x
    rcases seen.guard with yes | no
    · exact ih yes
    · cases no; contradiction

theorem Certificate.firstFailure (cert : Certificate source q) (count : args.size = q.decl.args.length)
    (run : History p runPolicy oracle q 0 (entrySlots q args) m h (before ++ refusal :: tail) ok out n k)
    (failed : cert.plan.scopes[before.length]? = some s) (earlier : Succeeded before) (no : refusal.ok = false) :
    let env : Tape := ⟨entrySlots q args, before ++ refusal :: tail⟩
    (∀ b ∈ cert.plan.scopes.zip before, Requested env b.1 b.2) ∧ Requested env s refusal ∧
    ∃ stack : List Duty, stack.map (·.held env) = (acquired cert.plan.scopes before).reverse ∧
      Accepts env ok out (s.refused cert.plan.ports before.length stack) tail := by
  dsimp only
  have run := cert.checked.accepts count run
  have inside := guards_opened _ run (by simp)
  obtain ⟨yes, requested, stack, items, _, done⟩ := inside.prefix rfl failed earlier no
  exact ⟨yes, requested, stack, by simpa using items, by simpa using done⟩

/-- At the first refused call in a certified lexical prefix, precisely
the previously successful owners reach their terminals. The argument
for each is the value from its own acquisition. -/
theorem Certificate.partialOrder (cert : Certificate source q) (count : args.size = q.decl.args.length)
    (run : History p runPolicy oracle q 0 (entrySlots q args) m h (before ++ refusal :: tail) ok out n k)
    (failed : cert.plan.scopes[before.length]? = some s) (earlier : Succeeded before) (no : refusal.ok = false) :
    Finalized (acquired cert.plan.scopes before).reverse tail := by
  obtain ⟨_, _, stack, items, done⟩ := cert.firstFailure count run failed earlier no
  rw [← items]
  exact done.refused

end Vive.Compiler.Correspondence.Marked
