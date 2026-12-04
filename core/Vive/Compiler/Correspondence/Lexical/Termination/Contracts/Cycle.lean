-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Calls
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Direct

/-! Normalize a single recurrent lexical segment under the contracts
    of its callees. The source invariant relates the live words to
    the original arguments. Each transfer either publishes a postcondition
    or returns to the segment with a smaller rank. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
namespace Contracts
def case_ (out more : TestPacket) : Packet → Prop
  | [] => True
  | tag::xs => if tag = 0 then out xs else more xs

def Claim (law : Law) (expr : Scalar) (input : Packet) (out more : TestPacket) :=
  ∀ {tr xs}, (expr.value (Labels.scope input)).Run tr (some xs) → Checked law tr → case_ out more xs

structure Cycle (arity : Nat) (law : Law) (first body : Scalar) (post : Spec) where
  invariant : Spec
  rank : Packet → Nat
  begins : ∀ args, args.length = arity → Claim law first args (post args) (invariant args)
  step : ∀ args ws, invariant args ws → Claim law body ws (post args) (fun next => invariant args next ∧ rank next < rank ws)

private def follows (out more : TestPacket) : Labels.Next n → Prop
  | .inr answer => returns out answer
  | .inl (_,s) => ∃ ws, s = Labels.scope ws ∧ more ws

private theorem route (h : case_ post more xs) : follows post more (Labels.route n (some xs)) := by
  cases xs with
  | nil => exact True.intro
  | cons tag ws =>
    by_cases z : tag = 0
    · simpa [case_,follows,Labels.route,z,Labels.publish,returns] using h
    · simp only [case_,Labels.route,z,if_false] at h ⊢
      split
      · exact ⟨ws,rfl,h⟩
      · exact True.intro

variable {send : Dispatch ι ω} {env : ι}

private theorem segment (ok : direct e) (names_ : Covered valid (calls e))
    (child : Enters send env valid law) (info : Claim law e ws post more) :
    Ends send (follows post more) (Code.compute env (Labels.segment n e (Labels.scope ws))) := by
  apply (compute (a := Labels.segment n e (Labels.scope ws)) (value e _ names_).handle child).weaken
  rintro _ ⟨_,ran,h⟩
  rcases (Computation.run_handle ..).mp ran with ⟨_|_,run,rfl⟩|⟨_,err,rfl⟩
  · exact True.intro
  · exact route (info run h)
  · exact ((ordinary _ _ ok).excludes err).elim

private def work (i : ι) (e : Scalar) (p : Labels.Cursor 1) :=
  ((control ι).label 1 (#[some e][p.1])).code i p.2

private theorem repeats (plan : Cycle width law e body post) (plain : direct body) (read : Covered ok (calls body))
    (children : Enters send env ok law) (h : plan.invariant args ws) (i : Fin 1) :
    Ends send (returns (post args)) (.loop (work env body) (i,Labels.scope ws)) := by
  induction ws using (measure plan.rank).wf.induction generalizing i with
  | h ws ih =>
    have only : i = 0 := by apply Fin.ext; have := i.isLt; change i.val = 0; omega
    subst i
    apply Ends.loop
    refine (segment (n := 1) plain read children (plan.step args ws h)).seq ?_
    rintro (⟨j,s⟩|out) result
    · obtain ⟨_,rfl,valid,smaller⟩ := result
      exact ih _ smaller valid j
    · exact .done result

def answers (p : TestPacket) : Flow → Prop
  | .inr (.answer x) => returns p x
  | _ => False

theorem Cycle.body (plan : Cycle width law start_ inner post)
    (first : direct start_) (body : direct inner)
    (main : Covered ok (calls start_)) (loop : Covered ok (calls inner)) (children : Enters send env ok law)
    (input : args.length = width) :
    Ends send (answers (post args)) (((control ι).labels start_ #[some inner]).code env (Labels.scope args)) := by
  have begin_ := segment (n := 1) first main children (plan.begins args input)
  have pair : Ends send (returns (post args))
      (.seq (Code.compute env (Labels.segment 1 start_ (Labels.scope args))) (Sum.elim (Code.loop (work env inner)) Code.done)) := by
    refine begin_.seq ?_
    rintro (⟨i,vars⟩|ws) next
    · obtain ⟨_,rfl,h⟩ := next
      exact repeats plan body loop children h i
    · exact .done next
  exact pair.seq fun _ ok => .done ok

theorem Cycle.straight (plan : Cycle width law start_ inner post) (first : direct start_)
    (main : Covered ok (calls start_)) (children : Enters send env ok law) (input : args.length = width) :
    Ends send (answers (post args)) (((control ι).labels start_ #[]).code env (Labels.scope args)) := by
  have begin_ := segment (n := 0) first main children (plan.begins args input)
  apply Ends.seq (Q := returns (post args))
  · apply Ends.seq begin_
    rintro (⟨i,_⟩|ws) next
    · exact i.elim0
    · exact .done next
  · exact fun _ ok => .done ok

end Contracts

end Termination

end Vive.Compiler.Correspondence.Lexical
