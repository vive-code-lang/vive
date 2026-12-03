-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory.Turn

/-! The claim sequence runs backward through the input queue
    regardless of scheduling. After a signal, at most one
    previously authorized claim can still pass its guard. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory

open Claim (Request Cells)
open Dialogue (Method)
open SharedCell (full)
open Provider.Shared (Cell install)
variable {f : Method p dst} {u : Scope} {start : Request}
variable {cs ds need give : Ledger} {s : Scene} {raised : Bool} {v : Value}
variable {r : Request} {m : Memory} {h k : Store}

inductive Timeline (f : Method p dst) (u : Scope) (r : Request) : Scene → Bool → List Mark → Scene → Bool → Prop where
  | nil : Timeline f u r a b [] a b
  | step (turn : Turn f u r a i op mid j) (tail : Timeline f u r mid j log last el) :
    Timeline f u r a i (op::log) last el

theorem follow (moves : Transfers f u.id start.policy start.pool cs log ds)
    (before : Coupled f u start raised s cs m h) (effects : Effects m h log n k) :
    ∃ t, Coupled f u start raised t ds n k ∧ Timeline f u start s (permit cs) log t (permit ds) := by
  induction moves generalizing s m h with
  | nil same =>
    cases effects
    rw [permit_perm same]
    exact ⟨s,before.perm same,.nil⟩
  | step uses local_ tail ih =>
    cases effects with | step sent after =>
    obtain ⟨t,next,act⟩ := (before.perm uses).turn local_ sent
    obtain ⟨z,finish,more⟩ := ih next after
    exact ⟨z,finish,.step (permit_perm uses ▸ act) more⟩

def claimAt : Mark → Option Nat | .claim _ i true => some i.toNat | _ => none
def claims (xs : List Mark) := xs.filterMap claimAt

theorem Timeline.claims (timeline : Timeline f u start s b xs t c) :
    Inventory.claims xs ++ (List.range t.jobs.size).reverse = (List.range s.jobs.size).reverse := by
  induction timeline with
  | nil => rfl
  | step op tail ih =>
    cases op <;> try exact ih
    · rename_i last _
      simp only [Inventory.claims,List.filterMap_cons,claimAt,List.cons_append]
      unfold Inventory.claims at ih
      rw [ih]
      simp only [take,Array.size_pop,← last,Nat.add_sub_cancel,List.range_succ,List.reverse_append]
      rfl
    · rename_i op; cases op <;> exact ih

theorem Timeline.cancelled (timeline : Timeline f u start s b xs t c) (set_ : s.flag = true) :
    t.flag = true ∧ (Inventory.claims xs).length + c.toNat ≤ b.toNat := by
  induction timeline with
  | nil => exact ⟨set_,by simp [Inventory.claims]⟩
  | step op tail ih =>
    cases op <;> try exact ih set_
    case signal => exact ih rfl
    case handle change => cases change <;> exact ih set_
    case read => simpa [Inventory.claims,claimAt,set_] using ih set_
    case release =>
      obtain ⟨yes,zero⟩ := ih set_
      exact ⟨yes,Nat.le_trans zero (Nat.zero_le _)⟩
    case claim =>
      obtain ⟨yes,zero⟩ := ih set_
      refine ⟨yes,?_⟩
      simp only [Inventory.claims,List.filterMap_cons,claimAt,List.length_cons,Bool.toNat_true,Bool.toNat_false] at *
      omega

theorem Timeline.after_signal (timeline : Timeline f u start s b (xs ++ .atomic (.set id_) :: ys) t c) :
    t.flag = true ∧ (Inventory.claims ys).length ≤ 1 := by
  induction xs generalizing s b with
  | cons a xs ih => cases timeline with | step _ rest => exact ih rest
  | nil =>
    cases timeline with | step op tail =>
    cases op with
    | handle change => cases change
    | signal =>
      obtain ⟨flag,bound⟩ := tail.cancelled rfl
      exact ⟨flag,by cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] at bound <;> omega⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory
