-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Granted

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Linear (role registers arguments outside placed NoLocals)
open FrameOccupancy.Composition (Inputs Matches)

theorem ClosedOver.move (h : ClosedOver d s ys) (xs : List Nat) : ClosedOver d (moveArgs s xs) ys := by
  intro i member live
  rw [moveArgs_value] at live
  split at live
  · contradiction
  · exact h i member live

theorem cleared (s : Slots) (xs : List Nat) (i : Nat) (hit : i ∈ xs) :
    (moveArgs s xs)[i]! = none := by simp only [moveArgs_value,hit,if_true]

theorem parkedCost {s : Slots} (cleared_ : ∀ i ∈ xs, s[i]! = none) (k) :
    count d s k = weight (cost d s k) (outside d xs) := by
  apply Linear.omitZero
  intro i _ passed
  simp [cost,credit,cleared_ i (by simpa using passed)]

theorem outsideCredit {parked whole : Slots} (closed : ClosedOver d parked xs)
    (keep : ∀ i ∉ xs, whole[i]! = parked[i]!) (hit : i ∈ outside d xs) :
    credit d whole i = credit d parked i := by
  have away : i ∉ xs := by simpa using (List.mem_filter.mp hit).2
  exact (credit_eq (keep _ away).symm (fun held j par => (keep _ (closed i hit held j par)).symm)).symm

theorem parkedCount (safe_ : ClosedOver d s xs) (k) :
    count d (moveArgs s xs) k = weight (cost d s k) (outside d xs) := by
  rw [parkedCost (cleared _ _)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hit
  rw [cost,cost,outsideCredit safe_ (fun j away => by simp [moveArgs_value,away]) hit]

theorem Route.matchCredit {whole body : Slots} (h : Route d child xs ws)
    (copy : ∀ j ∈ arguments child, whole[xs[j]!]! = body[j]!) (member : i ∈ arguments child) :
    credit d whole xs[i]! = credit child body i := by
  obtain ⟨type_,parent_,inArgs⟩ := h.2 _ member
  have bound : anchor d whole xs[i]! = anchor child body i := by
    unfold anchor
    rw [parent_]
    cases par : parent child i
    · rfl
    · rename_i j
      exact copy j (by simpa [par] using inArgs)
  simp only [credit,(h.1.2.2.2 i member).2,type_,copy i member,bound]

theorem Route.split (h : Route d child xs ws) (free : NoLocals child body) (closed : ClosedOver d parked xs)
    (cleared_ : ∀ i ∈ xs, parked[i]! = none) (copy : ∀ j ∈ arguments child, whole[xs[j]!]! = body[j]!)
    (keep : ∀ i ∉ xs, whole[i]! = parked[i]!) :
    count d whole = plus (count child body) (count d parked) := by
  rw [plus_comm]
  funext k
  simp only [plus,parkedCost cleared_,noLocals free]
  rw [count,weight.perm _ h.1.2.1,weight.append]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i hit
    rw [cost,cost,outsideCredit closed keep hit]
  · simp only [placed,weight,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j member
    simp only [Function.comp_apply,cost,h.matchCredit copy member]

theorem Route.copied (h : Route d q.decl xs ws)
    (prepared : prepareCall s xs ws = .ok (some (actual,parents))) (j : Nat) (member : j ∈ arguments q.decl) :
    s[xs[j]!]! = (entrySlots q actual)[j]! := by
  obtain ⟨_,rfl⟩ := h.1.plain member prepared
  have here := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (h.1.2.2.2 j member).1).1
  have inside := (List.getElem?_eq_some_iff.mp here).1
  rw [CallInventory.value_eq_join (entrySlots q _),entrySlots,Array.getElem?_append_left (by simpa using inside),
    List.getElem?_toArray,List.getElem?_map,here]
  rfl

theorem Route.entered (h : Route d q.decl xs ws) (closed : ClosedOver d s xs)
    (prepared : prepareCall s xs ws = .ok (some (actual,parents))) (free : NoLocals q.decl (entrySlots q actual)) :
    count d s = plus (count q.decl (entrySlots q actual)) (count d (moveArgs s xs)) :=
  h.split free (closed.move xs) (cleared _ _) (h.copied prepared) (fun j away => by simp [moveArgs_value,away])

theorem Route.publish (h : Route d child xs ws) (closed : ClosedOver d parked xs)
    (cleared_ : ∀ i ∈ xs, parked[i]! = none) (width : parked.size = d.slots.length)
    (free : NoLocals child body) (plain : ∀ j ∈ arguments child, parents = []) :
    count d (restoreArgs parked xs (restoreParents parents body)) = plus (count child body) (count d parked) := by
  apply h.split free closed cleared_
  · intro j member
    rw [plain _ member]
    exact h.1.installed member width
  · intro i away
    rw [CallInventory.value_eq_join,CallInventory.value_eq_join,Range.restore_unpassed _ _ _ _ away]

theorem Route.returned (h : Route d child xs ws) (closed : ClosedOver d (moveArgs s xs) xs)
    (width : s.size = d.slots.length) (prepared : prepareCall s xs ws = .ok (some (actual,parents)))
    (free : NoLocals child body) :
    count d (restoreArgs (moveArgs s xs) xs (restoreParents parents body)) =
      plus (count child body) (count d (moveArgs s xs)) :=
  h.publish closed (cleared _ _) (by simpa [moveArgs_size] using width) free (fun _ member => (h.1.plain member prepared).1)

theorem ownerType {s : Slots} (owned : credit d s i = some (.owner pool)) :
    role d i = some .pool ∧ itemType d i = pool.ty ∧ s[i]! ≠ none := by
  unfold credit classify at owned
  split at owned <;> try contradiction
  all_goals try split at owned
  all_goals cases Option.some.inj owned <;> simp_all

theorem Captures.exterior (pass : Captures d row xs) (seen : Matches rs args row s)
    (route : Route d q.decl xs ws) (prepared : prepareCall s xs ws = .ok (some (actual,parents)))
    (free : NoLocals q.decl (entrySlots q actual)) (valid : Ledger tags m (plus (count d s) other))
    (outer : Backed other) : Backed (plus (count d (moveArgs s xs)) other) := by
  rw [route.entered (closedOver seen pass.1) prepared free] at valid
  apply valid.exterior outer
  intro pool active
  have held : ∃ j ∈ arguments q.decl, credit d s xs[j]! = some (.owner pool) := by
    apply Classical.byContradiction
    intro none
    apply active
    rw [noLocals free]
    apply weight.zero
    intro j member
    have missing : credit d s xs[j]! ≠ some (.owner pool) := fun h => none ⟨j,member,h⟩
    rw [route.matchCredit (route.copied prepared) member] at missing
    simp [cost,unit,missing]
  obtain ⟨j,hit,claim⟩ := held
  have placed_ : xs[j]! ∈ registers d := route.1.2.1.mem_iff.mpr
    (List.mem_append_right _ (List.mem_map_of_mem (f := fun k => xs[k]!) hit))
  have passed : xs[j]! ∈ xs := List.mem_of_getElem?
    (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (route.1.2.2.2 j hit).1).1)
  obtain ⟨role_,ty,live⟩ := ownerType claim
  have bound := pass.2 _ placed_ passed role_ (fun vacant => live (spare seen vacant))
  rw [ty] at bound
  apply NoBorrows.quiet
  intro i mem type_ nonowner
  rw [moveArgs_value]
  split <;> rename_i inside
  · rfl
  · exact spare seen (bound i (by simp [outside,mem,inside]) type_ nonowner)

end Vive.Core.Reference.Ownership.Arena.Scoped
