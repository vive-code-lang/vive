-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerMap.Lookup
import Vive.Core.Reference.Library.WordMap.Write.Model

/-! A write keeps the key allocation already resident on a hit.
    Rehashing and replacement preserve every other structural lookup. -/
namespace Vive.Core.Reference.Library.OwnerMap.Write
open ContentKey
variable {K : Type} [ContentKey K] [DecidableEq K]
open WordMap.Write (Request)
variable (r : Request K) (q : WordMap.Write.Operation)

private theorem chosen : same r.key r.query := Table.selection r.table r.query

/-- A write affects only entries matching the query contents. -/
theorem residents (x : Pair K) :
    x∈(r.final q).entries ↔ if r.writes q ∧ same x.key r.query then x=r.item else x∈r.table.entries := by
  have g := r.guarantee q
  have v : Table.Valid r.table := r.invariant
  have slot : x∈(r.final q).entries ↔ (r.final q).get x.key=some x.value := by
    rw [WordMap.Table.member,g.valid.unique.lookup]
  have before : x∈r.table.entries ↔ r.table.get x.key=some x.value := by
    rw [WordMap.Table.member,r.valid.unique.lookup]
  rw [slot,g.lookup]
  by_cases edit : r.writes q ∧ x.key=r.key
  · have yes : r.writes q ∧ same x.key r.query := ⟨edit.1,edit.2.symm ▸ chosen r⟩
    rw [if_pos yes,if_pos edit]
    constructor
    · intro e
      cases x with
      | mk key value =>
        have k : key=r.key := edit.2
        have v : value=r.value := (Option.some.inj e).symm
        rw [k,v];rfl
    · intro e;rw [e];rfl
  · rw [if_neg edit,←before]
    split
    · rename_i yes
      exact ⟨fun m => (edit ⟨yes.1,(v.selected_iff _ m).mp yes.2⟩).elim,fun eq => (edit ⟨yes.1,congrArg WordMap.Pair.key eq⟩).elim⟩
    · rfl

theorem valid : Table.Valid (r.final q) := by
  have w := (r.guarantee q).valid
  refine ⟨w.layout,w.load,?_,w.reachable⟩
  intro i j a b f g equated
  have lhs := (residents r q a).mp (((r.final q).member a).mpr ⟨i,f⟩)
  have rhs := (residents r q b).mp (((r.final q).member b).mpr ⟨j,g⟩)
  rw [same_congruent equated] at lhs
  have eq : a=b := by
    split at lhs <;> rename_i change_
    · rw [if_pos change_] at rhs
      exact lhs.trans rhs.symm
    · rw [if_neg change_] at rhs
      obtain ⟨p,u⟩ := (r.table.member a).mp lhs
      obtain ⟨z,v⟩ := (r.table.member b).mp rhs
      have original : Table.Valid r.table := r.invariant
      rw [original.unique _ _ _ _ u v equated] at u
      exact Option.some.inj (u.symm.trans v)
  subst b;exact w.unique i j _ _ _ f g

theorem updated (k : K) :
    (Table.search (r.final q) k).get =
      if r.writes q ∧ same k r.query then some r.item else (Table.search r.table k).get := by
  have ok := valid r q
  by_cases edit : r.writes q ∧ same k r.query
  · rw [if_pos edit,Table.hits ok]
    have yes : same r.item.key r.query := chosen r
    refine ⟨?_,same_of_match yes edit.2⟩
    rw [residents,if_pos (And.intro edit.1 yes)]
  · rw [if_neg edit]
    apply Option.ext
    intro x
    change _=some x ↔ _=some x
    rw [Table.hits ok,Table.hits (show Table.Valid r.table from r.invariant)]
    by_cases accepts : same x.key k
    · rw [residents,same_congruent accepts,if_neg edit]
    · simp [accepts]
end Vive.Core.Reference.Library.OwnerMap.Write
