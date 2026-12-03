-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Invocation

/-! A native call may have a refusal edge to its own program counter.
    A retry preserving the local frame can change the host state and
    memory. Every completed execution includes finitely many such
    refusals followed by the response taken by its continuation. -/
namespace Vive.Core.Reference.Provider

open Machine

/-- The last response followed the selected continuation. The count
    records refusals that revisited the same native call. -/
inductive Attempt (oracle : Oracle σ) (retry : Bool) (leaf : NativeLeaf) (args : Slots) :
    Memory → σ → Nat → Effect → σ → Prop where
  | stop (reply : oracle leaf args m h out k) (terminal : retry → out.ok) :
    Attempt oracle retry leaf args m h 0 out k
  | again (repeat_ : retry) (reply : oracle leaf args m h failed next) (declined : failed.ok = false)
      (tail : Attempt oracle retry leaf args failed.mem next n out k) :
    Attempt oracle retry leaf args m h (n+1) out k

theorem Attempt.terminal (t : Attempt oracle retry leaf args m h n out k) (retry_ : retry) : out.ok := by
  induction t with
  | stop _ term => exact term retry_
  | again _ _ _ _ ih => exact ih

theorem Attempt.once (t : Attempt oracle false leaf args m h n out k) : n = 0 ∧ oracle leaf args m h out k := by
  cases t with
  | stop done _ => exact ⟨rfl,done⟩
  | again repeat_ _ _ _ => contradiction

variable {f : Machine.Frame} {callee : CheckedProc} {retry : Bool} {oracle : Oracle σ}

theorem Execution.attempt
    (site : f.proc.code[f.pc]? = some (.step (.call name types args windows) yes no))
    (prep : prepareCall f.slots args windows = .ok (some (values,parents)))
    (resolved : findProc p name = .ok callee) (native : callee.decl.nativeLeaf = some leaf)
    (loop : ∀ m h failed k, oracle leaf values m h failed k → retry → failed.ok = false →
      resume f args parents yes no failed = f) :
    Execution p policy oracle f stack m host result mem final ↔
      ∃ n out k, Attempt oracle retry leaf values m host n out k ∧
        Execution p policy oracle (resume f args parents yes no out) stack out.mem k result mem final := by
  constructor
  · intro path
    induction path with
    | stop last =>
      obtain ⟨_,_,bad⟩ := (Step.native_iff site prep resolved native).mp last
      cases bad
    | next first _ ih =>
      obtain ⟨out,response,eq⟩ := (Step.native_iff site prep resolved native).mp first
      cases eq
      by_cases done : retry → out.ok
      · exact ⟨0,out,_,.stop response done,by assumption⟩
      have again : retry ∧ out.ok = false := by cases retry <;> cases ok : out.ok <;> simp [ok] at done ⊢
      rw [loop _ _ _ _ response again.1 again.2] at ih
      obtain ⟨n,last,k,trace,rest⟩ := ih site prep loop
      exact ⟨n+1,last,k,.again again.1 response again.2 trace,rest⟩
  · rintro ⟨n,out,k,t,rest⟩
    induction t with
    | stop done _ => exact .next (.foreign (.dispatch site prep resolved native done)) rest
    | again repeat_ refused declined _ ih =>
      apply Execution.next (.foreign (.dispatch site prep resolved native refused))
      rw [loop _ _ _ _ refused repeat_ declined]
      exact ih rest

/-- A completed ordinary invocation has the same unique answer in
    every provider extension, including one with nondeterministic replies. -/
theorem Execution.ordinary_iff {after : Memory} (done : Machine.exec p policy fuel f stack m = .ok (expected,after)) :
    Execution p policy oracle f stack m h result mem k ↔ result = expected ∧ mem = after ∧ k = h := by
  induction fuel generalizing f stack m with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨next,ran,rest⟩ := Result.bind_ok done
    rw [Execution.after ran]
    cases next with
    | stop res m => cases Except.ok.inj rest; simp [After,eq_comm]
    | next f stack m => exact ih rest

/-- Refused retries can mutate unrelated state. A projection that they
    preserve has the same value when the terminal response begins. -/
theorem Attempt.projection {π : σ → α} (run : Attempt oracle retry leaf args m h n out k)
    (same : ∀ m h v k, oracle leaf args m h v k → v.ok = false → π k = π h) :
    ∃ mid state, π state = π h ∧ oracle leaf args mid state out k := by
  induction run with
  | stop reply _ => exact ⟨_,_,rfl,reply⟩
  | again _ reply no _ ih =>
    obtain ⟨mid,state,prior,terminal⟩ := ih
    exact ⟨mid,state,prior.trans (same _ _ _ _ reply no),terminal⟩

end Vive.Core.Reference.Provider
