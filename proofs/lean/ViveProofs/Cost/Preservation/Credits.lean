-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Preservation.Index

/-! Each removed outcome consumes at most one notification per incoming forwarding edge. -/
namespace ViveProofs.Cost.Preservation

open Vive.Core CallFrame

private def unitCharge (plan : Plan) (k : Claim) := if k ∈ plan then 1 else 0
private def matchesKey (k x : Claim) := if k = x then 1 else 0

private theorem taken (has : k ∈ plan) (x : Claim) : unitCharge (plan.erase k) x + matchesKey k x = unitCharge plan x := by
  by_cases eq : k = x
  · subst x; simp [matchesKey,unitCharge,has]
  simp [matchesKey,unitCharge,eq,Std.HashSet.mem_erase]

private theorem matching (k : Claim) (i : Formal) :
    matchesKey k (i.1,i.2,true) + matchesKey k (i.1,i.2,false) = if formal k = i then 1 else 0 := by
  rcases k with ⟨_,_,s⟩
  cases i
  cases s <;> simp [matchesKey,formal]

private def sides (plan : Plan) (i : Formal) := unitCharge plan (i.1,i.2,true) + unitCharge plan (i.1,i.2,false)

private theorem sides_le (plan) (i) : sides plan i ≤ 2 := by
  unfold sides unitCharge
  split <;> split <;> omega

private theorem remove (has : k ∈ plan) (i : Formal) :
    sides (plan.erase k) i + (if formal k = i then 1 else 0) = sides plan i := by
  rw [←matching]
  have a := taken has (i.1,i.2,true)
  have b := taken has (i.1,i.2,false)
  unfold sides
  omega

/-- Each forwarding occurrence pays for rechecking its parent
    when either child outcome loses its claim. -/
def credits (plan : Plan) (rows : List Edge) := (rows.map fun p=>sides plan p.2).sum

theorem credits_le (plan) (rows) : credits plan rows ≤ 2 * rows.length := by
  induction rows with
  | nil => simp [credits]
  | cons e es ih =>
    have h := sides_le plan e.2
    change sides plan e.2 + credits plan es ≤ 2 * (es.length+1)
    omega

theorem spent (has : k ∈ plan) (rows : List Edge) :
    credits (plan.erase k) rows + (incoming rows (formal k)).length = credits plan rows := by
  induction rows with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨p,c⟩ := e
    have h := remove has c
    change sides (plan.erase k) c + credits (plan.erase k) es + _ = sides plan c + credits plan es
    by_cases eq : formal k = c
    · rw [if_pos eq] at h
      rw [show incoming ((p,c)::es) (formal k) = p::incoming es (formal k) by simp [incoming,eq]]
      rw [List.length_cons]; omega
    · rw [if_neg eq] at h
      rw [show incoming ((p,c)::es) (formal k) = incoming es (formal k) by simp [incoming,eq]]
      omega

end ViveProofs.Cost.Preservation
