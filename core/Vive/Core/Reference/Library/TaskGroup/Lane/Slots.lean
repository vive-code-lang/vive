-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Lane.State

/-! Recover the visible operands of a lane from the matching reply.
    Private worker slots can have arbitrary contents. -/
namespace Vive.Core.Reference.Library.TaskGroup.Lane

open Claim (Request)
open SharedCell (acquired restored)
open Dialogue (Env itemAt)
variable {id : Handles} {r : Request} {e : Env}

def initial (id : Handles) (r : Request) := Env.initial (id.args r.pool) r.memory r.policy

abbrev arg (e : Env) (n i : Nat) := ((e.values n)[i]!).getD (.word 0)
abbrev scalar (e : Env) (n i : Nat) := (Dialogue.parameters e).scalar (n,i)

theorem checkProfile (h : Prefix (tokenArgs id) slots) : (check.on ok).holds (tokenArgs id) slots := by
  simp only [check,Dialogue.Replies.on_uniform]
  intro i hi
  have eq : i = 0 := by change i < 1 at hi; omega
  subst i
  exact h.read 0 (by change 0 < 1; decide)

theorem claimReply (h : Prefix (if ok then r.obtained else r.args) slots) : (claim.on ok).holds r.args slots := by
  cases ok
  all_goals
    intro i hi
    change i < 4 at hi
    rw [h.read i hi]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  all_goals first | rfl | exact ⟨_,rfl⟩

theorem claimProfile (h : Prefix r.outputs slots) : (claim.on r.ok).holds r.args slots :=
  claimReply h

theorem workProfile (h : Prefix (worked ok x) slots) : (work.on ok).holds args slots := by
  cases ok <;> intro i hi
  all_goals
    change i < 3 at hi
    rw [h.read i hi]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  all_goals first | rfl | exact ⟨_,rfl⟩

theorem received (h : Prefix (worked ok x) (e.values n)) : arg e n (if ok then 1 else 2) = x := by
  unfold arg
  cases ok
  · simp only [Bool.false_eq_true,if_false]; rw [h.read 2 (by change 2 < 3; decide)]; rfl
  · simp only [if_true]; rw [h.read 1 (by change 1 < 3; decide)]; rfl

theorem ticket (h : Prefix r.obtained (e.values n)) : scalar e n 3 = r.index := by
  change (match arg e n 3 with | .word v => v | _ => 0) = _
  simp only [arg,h.read 3 (by change 3 < 4; decide)]
  rfl

theorem released (h : Prefix (restored id.queue) (e.values n)) : arg e n 2 = SharedCell.handle id.queue := by
  simp only [arg,h.read 2 (by change 2 < 3; decide)]; rfl

theorem kept (h : e.values n = id.args r.pool) : e.slots #[itemAt n 2] = tokenArgs id := by
  change #[some (arg e n 2)] = _
  unfold arg; rw [h]; rfl

theorem support (h : Prefix (acquired id.queue r.original) (e.values n)) :
    e.slots #[itemAt n 1,itemAt n 2,.vacant] = unlockArgs id r.original := by
  change #[some (arg e n 1),some (arg e n 2),none] = _
  simp only [arg,h.read 1 (by change 1 < 3; decide),h.read 2 (by change 2 < 3; decide)]; rfl

theorem claiming (h : Prefix (acquired id.queue r.original) (e.values 1)) (first : e.values 2 = id.args r.pool) :
    e.slots #[itemAt 1 2,itemAt 2 1,.vacant,.vacant] = r.args := by
  change #[some (arg e 1 2),some (arg e 2 1),none,none] = _
  simp only [arg,h.read 2 (by change 2 < 3; decide),first]; rfl

theorem surrender (h : Prefix (acquired id.queue r.original) (e.values 2)) (got : Prefix r.obtained (e.values 0)) :
    e.slots #[itemAt 2 1,itemAt 0 0,.vacant] = unlockArgs id r.rest := by
  change #[some (arg e 2 1),some (arg e 0 0),none] = _
  simp only [arg,h.read 1 (by change 1 < 3; decide),got.read 0 (by change 0 < 4; decide)]; rfl

theorem removed (h : Prefix r.obtained (e.values 1)) : e.slots #[itemAt 1 2,.vacant,.vacant] = workArgs r.item := by
  change #[some (arg e 1 2),none,none] = _
  simp only [arg,h.read 2 (by change 2 < 4; decide)]; rfl

theorem returnedArgs (h : Prefix (restored id.queue) (e.values 0)) (first : e.values n = id.args r.pool) :
    e.slots #[itemAt 0 2,itemAt n 1,itemAt n 2] = id.args r.pool := by
  change #[some (arg e 0 2),some (arg e n 1),some (arg e n 2)] = _
  rw [released h]
  simp only [arg,first]; rfl

theorem assembled (first : e.values (n+5) = id.args r.pool) (claim_ : Prefix r.obtained (e.values (n+2)))
    (share : Prefix (restored id.queue) (e.values (n+1))) (result : Prefix (worked ok x) (e.values n)) :
    e.slots #[itemAt (n+1) 2,itemAt (n+5) 1,itemAt (n+5) 2,itemAt (n+5) 1,Dialogue.wordAt (n+2) 3,insert n ok] =
      submission id r ok x := by
  change #[some (arg e (n+1) 2),some (arg e (n+5) 1),some (arg e (n+5) 2),some (arg e (n+5) 1),
    word (scalar e (n+2) 3),some (outcome ok (arg e n (if ok then 1 else 2)))] = _
  rw [ticket claim_,released share,received result]
  simp only [arg,first]; rfl

end Vive.Core.Reference.Library.TaskGroup.Lane
