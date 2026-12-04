-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Contract
import Vive.C.Sync.Joined.Schedule

/-! The two workers have a single race. Before the first cancellation, the sibling can consume any finite number of clear polls. Its next poll observes the signal, and its refusal posts a second cancellation. The successful jobs make no calls inside the scope. -/
namespace Vive.C.Sync.TaskPair

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)

inductive Phase where
  | quiet | waiting | signaled | observed | done
  deriving DecidableEq, Repr

namespace Phase

def start (z : Bool) := if z then waiting else quiet
def flag : Phase → UInt64 | quiet | waiting => 0 | _ => 1
def finished : Phase → Bool | quiet | done => true | _ => false
def need : Phase → List Side
  | quiet | done => []
  | waiting => [.left,.right,.right]
  | signaled => [.right,.right]
  | observed => [.right]

def predict : Phase → Side → Option (Recipe × Phase)
  | waiting,.left => some (cancel,signaled)
  | waiting,.right => some (poll 0,waiting)
  | signaled,.right => some (poll 1,observed)
  | observed,.right => some (cancel,done)
  | _,_ => none

def next (p : Phase) (s : Side) := ((p.predict s).map Prod.snd).getD p

def after_ (p : Phase) : List Side → Phase
  | [] => p
  | s :: ss => (p.next s).after_ ss

def log (p : Phase) : List Side → List Recipe
  | [] => []
  | s :: ss => ((p.predict s).map Prod.fst).toList ++ (p.next s).log ss

def reaction (retries : Nat) : Phase → List Recipe
  | waiting => reactions true retries
  | signaled => [poll 1,cancel]
  | observed => [cancel]
  | _ => []

@[simp] theorem init_flag : (start z).flag = 0 := by cases z <;> rfl
theorem advance (one : predict p s = some (r,q)) : next p s = q := by simp [next,one]
theorem skip (one : predict p s = none) : next p s = p := by simp [next,one]

private theorem more (s : Side) (p : Phase) (n : Nat) :
    ∃ m, ((p.predict s).map Prod.fst).toList ++ reaction n (p.next s) = reaction m p := by
  cases p <;> cases s <;> first | exact ⟨0,rfl⟩ | exact ⟨n+1,rfl⟩

theorem prepend (pred : predict p s = some (q,ph)) (n : Nat) : ∃ m, q :: reaction n ph = reaction m p := by
  simpa [pred,advance pred] using more s p n

theorem response (done_ : finished (after_ p ss)) : ∃ n, log p ss = reaction n p := by
  induction ss generalizing p with
  | nil => cases p <;> first | contradiction | exact ⟨0,rfl⟩
  | cons s ss ih =>
    obtain ⟨n,h⟩ := ih done_
    rw [log,h]; exact more s p n

theorem result (done_ : finished (after_ (start z) ss)) : ∃ n, log (start z) ss = reactions z n := by
  cases z <;> exact response done_

theorem consumed (s : Side) (p : Phase) : (p.next s).need = if p.need.head? = some s then p.need.tail else p.need := by
  cases p <;> cases s <;> rfl

theorem completed : finished (after_ p ss) ↔ p.need.Sublist ss := by
  induction ss generalizing p with
  | nil => cases p <;> simp [after_,finished,need]
  | cons s ss ih => rw [after_,ih,Joined.sublist,consumed]

def choose (z : Bool) (n : Nat) := if z then List.replicate n Side.right ++ waiting.need else []

theorem realization (z : Bool) (n : Nat) :
    ((start z).after_ (choose z n)).finished ∧ (start z).log (choose z n) = reactions z n := by
  cases z
  · exact ⟨rfl,rfl⟩
  · induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih => exact ⟨ih.1,congrArg (List.cons (poll 0)) ih.2⟩

theorem fair (f : Joined.Fair s) (p : Phase) (i : Nat) : ∃ n, (p.after_ (Joined.selection s i n)).finished := by
  obtain ⟨n,supplied⟩ := f.supplies p.need i
  exact ⟨n,completed.mpr supplied⟩

end Phase

end Vive.C.Sync.TaskPair
