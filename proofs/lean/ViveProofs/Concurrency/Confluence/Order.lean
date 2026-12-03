-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler

/-! Canonical order of visits in a completed fork/join computation.
    At a parked join, list the left worker's turns, then the right
    worker's turns, then the continuing caller's turns. The clock counts
    collection of each join as one turn. Interleaving the two workers
    permutes that list and preserves the total number of turns. -/
namespace ViveProofs.Concurrency.Confluence
open Vive.Core Reference

/-- The data used by ordinary instruction semantics, including saved
    caller slots and window descriptors. -/
structure Thread where
  frame : Machine.Frame
  stack : List Machine.Continuation

inductive Job where
  | live (a : Thread)
  | done (stop : Machine.Stop)
  | join (caller : Thread) (site : Parallel.Site) (left right : Job)

def resume (a : Thread) (site : Parallel.Site) (l r : Bool) (xs ys : Slots) : Job :=
  let slots := restoreArgs (restoreArgs a.frame.slots site.left.slots xs) site.right.slots ys
  .live {a with frame := {a.frame with pc := site.continuation l r,slots}}

abbrev Relation := Thread → Job → Prop

def Determines (R S : Relation) := ∀ {a u v}, R a u → S a v → v = u

/-- An instruction or the collection of a join, at any depth. -/
inductive Step (R : Relation) : Job → Job → List Thread → Prop where
  | live (move : R a next) : Step R (.live a) next [a]
  | left (step : Step R l u xs) : Step R (.join a site l r) (.join a site u r) xs
  | right (step : Step R r v xs) : Step R (.join a site l r) (.join a site l v) xs
  | collect : Step R (.join a site (.done (.returned l xs)) (.done (.returned r ys))) (resume a site l r xs ys) []
  | faultLeft : Step R (.join a site (.done (.fault m)) r) (.done (.fault m)) []
  | faultRight : Step R (.join a site l (.done (.fault m))) (.done (.fault m)) []

inductive Run (R : Relation) : Job → Nat → Nat → Job → List Thread → Prop where
  | stop : Run R t 0 0 t []
  | idle : Run R (.done result_) n 0 (.done result_) []
  | next (step : Step R t u here) (more : Run R u n k v xs) : Run R t (n+1) (k+1) v (here++xs)

theorem Run.within (run : Run R t n k v xs) : k ≤ n := by
  induction run <;> omega

/-- A completed computation in canonical left-then-right order.
    Refusal participates in the join's ordinary continuation choice. -/
inductive Eval (R : Relation) : Job → Nat → Bool → Slots → List Thread → Prop where
  | done : Eval R (.done (.returned ok slots)) 0 ok slots []
  | live (move : R a next) (more : Eval R next n ok slots xs) : Eval R (.live a) (n+1) ok slots (a::xs)
  | join (left : Eval R l i bl ls xs) (right : Eval R r j br rs ys)
      (then_ : Eval R (resume a site bl br ls rs) k ok slots zs) :
      Eval R (.join a site l r) (i+j+k+1) ok slots (xs++ys++zs)

private theorem beforeLeft {now left old : List Thread} (order : (now++left).Perm old) :
    (now++(left++right++after)).Perm (old++right++after) := by
  simpa only [List.append_assoc] using (order.append_right (right++after))

private theorem beforeRight {now right old : List Thread} (order : (now++right).Perm old) :
    (now++(left++right++after)).Perm (left++old++after) := by
  have first := (List.perm_append_comm (l₁ := now) (l₂ := left)).append_right (right++after)
  have second := (order.append_right after).append_left left
  simp only [List.append_assoc] at first second ⊢
  exact first.trans second

private theorem Step.prepend (step : Step R a b now) (eval : Eval R b n ok slots tail) :
    ∃ xs, Eval R a (n+1) ok slots xs ∧ (now++tail).Perm xs := by
  induction step generalizing n ok slots tail with
  | live h => exact ⟨_,.live h eval,.refl _⟩
  | collect => exact ⟨_,by simpa only [Nat.zero_add] using Eval.join .done .done eval,.refl _⟩
  | faultLeft | faultRight => cases eval
  | left _ ih =>
    cases eval with
    | join l r next =>
      obtain ⟨_,more,ord⟩ := ih l
      exact ⟨_,by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Eval.join more r next,beforeLeft ord⟩
  | right _ ih =>
    cases eval with
    | join l r next =>
      obtain ⟨_,more,ord⟩ := ih r
      exact ⟨_,by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Eval.join l more next,beforeRight ord⟩

private theorem Step.remove (det : Determines R S) (step : Step S a b now) (eval : Eval R a n ok slots xs) :
    ∃ k tail, n = k+1 ∧ Eval R b k ok slots tail ∧ (now++tail).Perm xs := by
  induction step generalizing n ok slots xs with
  | live h =>
    cases eval with
    | live p rest => cases det p h; exact ⟨_,_,rfl,rest,.refl _⟩
  | collect =>
    cases eval with
    | join l r next => cases l; cases r; exact ⟨_,_,by omega,next,.refl _⟩
  | faultLeft => cases eval with | join l => cases l
  | faultRight => cases eval with | join _ r => cases r
  | left _ ih =>
    cases eval with
    | join l r next =>
      obtain ⟨_,_,count,more,ord⟩ := ih l
      exact ⟨_,_,by omega,.join more r next,beforeLeft ord⟩
  | right _ ih =>
    cases eval with
    | join l r next =>
      obtain ⟨_,_,count,more,ord⟩ := ih r
      exact ⟨_,_,by omega,.join l more next,beforeRight ord⟩

private theorem Run.rewind (run : Run R t n k u xs) (stop : u = .done (.returned ok slots)) :
    ∃ ys, Eval R t k ok slots ys ∧ xs.Perm ys := by
  induction run with
  | stop | idle => cases stop; exact ⟨[],.done,.refl _⟩
  | next step _ ih =>
    obtain ⟨ys,eval,ord⟩ := ih stop
    obtain ⟨_,more,trace⟩ := step.prepend eval
    exact ⟨_,more,(ord.append_left _).trans trace⟩

theorem Run.finished (run : Run R t n k (.done (.returned ok slots)) xs) :
    ∃ ys, Eval R t k ok slots ys ∧ xs.Perm ys := run.rewind rfl

theorem Eval.follow (eval : Eval R t k ok slots xs) (det : Determines R S) (run : Run S t n used u ys) :
    ∃ rest, Eval R u (k-n) ok slots rest ∧ (ys++rest).Perm xs := by
  induction run generalizing k xs with
  | stop => exact ⟨_,eval,.refl _⟩
  | idle => cases eval; exact ⟨[],by simpa using Eval.done,.refl _⟩
  | next step _ ih =>
    obtain ⟨k',_,rfl,then_,order⟩ := Step.remove (R := R) (S := S) det step eval
    obtain ⟨_,finish,same⟩ := ih then_
    exact ⟨_,by simpa using finish,by rw [List.append_assoc]; exact (same.append_left _).trans order⟩

theorem Eval.atEnd (eval : Eval R t 0 ok slots xs) : t = .done (.returned ok slots) ∧ xs = [] := by
  cases eval; exact ⟨rfl,rfl⟩

theorem Eval.completed (eval : Eval R t k ok slots xs) (det : Determines R S) (run : Run S t n used u ys) (fuel : k ≤ n) :
    u = .done (.returned ok slots) ∧ ys.Perm xs := by
  obtain ⟨_,rest,same⟩ := eval.follow det run
  rw [Nat.sub_eq_zero_of_le fuel] at rest
  obtain ⟨h,rfl⟩ := rest.atEnd
  exact ⟨h,by simpa using same⟩

end ViveProofs.Concurrency.Confluence
