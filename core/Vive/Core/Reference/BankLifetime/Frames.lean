-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Evolution
import Vive.Core.Reference.FrameOccupancy.Moving

namespace Vive.Core.Reference.BankLifetime
open System (Row Word)

variable {ss us : Slots} {rs ts : Array Row} {i j : Nat} {v u : Option Value} {r t : Row}

def Grows (v u : Option Value) : Prop :=
  ∀ id ys, u = some (.owner id ys) → ∃ xs, v = some (.owner id xs) ∧ xs.size ≤ ys.size

theorem Grows.same (v : Option Value) : Grows v v :=
  fun _ _ held => ⟨_,held,Nat.le_refl _⟩

theorem Grows.since (v : Grows old new) (name : r.bank = t.bank) (stamp : epoch r = epoch t)
    (cursor : r.next = t.next) : Since r old t new := by
  refine ⟨name,Nat.le_of_eq cursor,?_⟩
  intro id ys held
  obtain ⟨xs,origin,extent⟩ := v _ _ held
  exact .inl ⟨xs,origin,stamp,extent⟩

theorem Grows.replace (slot : ss[i]! = some (.owner token xs)) (size : xs.size ≤ ys.size) :
    Grows ss[i]! (some (.owner token ys)) := by
  intro id ws held
  cases held
  exact ⟨xs,slot,size⟩

def Retains (ss us : Slots) : Prop := ∀ i : Nat, Grows ss[i]! us[i]!

theorem Retains.same (ss : Slots) : Retains ss ss := fun _ => .same _

theorem Grows.setAt (h : Grows u v) (ss : Slots) (i : Nat) : Grows u (ss.set! i v)[i]! := by
  rw [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,if_pos rfl]
  split
  · exact h
  · simp [Grows]

theorem Retains.set (h : Grows ss[i]! v) : Retains ss (ss.set! i v) := by
  intro j
  by_cases eq : i = j
  · subst j
    exact h.setAt ss i
  · rw [Ownership.set_other _ _ eq]; exact .same _

theorem Retains.trans (x : Retains ss us) (y : Retains us vs) : Retains ss vs := by
  intro i id zs held
  obtain ⟨ys,middle,more⟩ := y i id _ held
  obtain ⟨xs,before,step⟩ := x i id _ middle
  exact ⟨xs,before,Nat.le_trans step more⟩

theorem Evolution.remap (loc : Nat → Nat) (injective : ∀ i j, loc i = loc j → i = j)
    (link : ∀ (j : Nat) t, ts[j]? = some t → ∃ r, rs[loc j]? = some r ∧ Since r ss[loc j]! t us[j]!) :
    Evolution ss rs us ts := by
  constructor
  · intro named i j x y left right eq
    obtain ⟨_,u,old⟩ := link i x left
    obtain ⟨_,v,new⟩ := link j y right
    exact injective _ _ (named _ _ _ _ u v (old.name.trans (eq.trans new.name.symm)))
  · intro j row at_
    obtain ⟨r,source,follows⟩ := link j row at_
    exact ⟨loc j,r,source,follows⟩

theorem Evolution.pointwise (link : ∀ (j : Nat) t, ts[j]? = some t → ∃ r, rs[j]? = some r ∧ Since r ss[j]! t us[j]!) :
    Evolution ss rs us ts := .remap id (fun _ _ h => h) link

theorem Retains.evolution (h : Retains ss us) : Evolution ss rs us rs :=
  .pointwise (fun _ _ found => ⟨_,found,(h _).since rfl rfl rfl⟩)

theorem Evolution.change (there : ∀ (j : Nat), i ≠ j → us[j]! = ss[j]!)
    (here : ∀ r, rs[i]? = some r → Since r ss[i]! t us[i]!) : Evolution ss rs us (rs.set! i t) := by
  apply Evolution.pointwise
  intro j new at_
  by_cases eq : i = j
  · subst j
    have room := (Array.getElem?_eq_some_iff.mp at_).1
    simp only [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] at room
    simp [Array.set!_eq_setIfInBounds,room] at at_
    subst new
    exact ⟨_,getElem?_pos rs i room,here _ (getElem?_pos rs i room)⟩
  · simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne eq] at at_
    rw [there j eq]
    exact ⟨_,at_,.same _ _⟩

def flip (i j k : Nat) := if k = i then j else if k = j then i else k

private theorem twice (i j k : Nat) : flip i j (flip i j k) = k := by
  unfold flip; split <;> split <;> simp_all

def swap (rs : Array Row) (i j : Nat) :=
  (rs.set! i (rs[j]?.getD (Row.empty 0))).set! j (rs[i]?.getD (Row.empty 0))

theorem Evolution.move (left : i < rs.size) (right : j < rs.size) :
    Evolution ss rs ((ss.set! i none).set! j ss[i]!) (swap rs i j) := by
  apply Evolution.remap (flip i j) (fun a b h => by simpa [twice] using congrArg (flip i j) h)
  intro k r held
  by_cases toDest : k = j
  · subst k
    have swap_ : flip i j j = i := by unfold flip; split <;> simp_all
    rw [swap_]
    simp [swap,Array.set!_eq_setIfInBounds,right,left] at held
    subst r
    refine ⟨_,getElem?_pos rs i left,Grows.since ?_ rfl rfl rfl⟩
    exact (Grows.same _).setAt _ _
  rw [Ownership.set_other _ _ (Ne.symm toDest)]
  by_cases fromSrc : k = i
  · subst k
    simp [swap,Array.set!_eq_setIfInBounds,left,right,Ne.symm toDest] at held
    subst r
    rw [show flip i j i = j by simp [flip]]
    refine ⟨_,getElem?_pos rs j right,Grows.since ?_ rfl rfl rfl⟩
    exact (show Grows ss[j]! none by simp [Grows]).setAt _ _
  · simp [swap,Array.set!_eq_setIfInBounds,Ne.symm fromSrc,Ne.symm toDest] at held
    simp only [flip,fromSrc,toDest,↓reduceIte]
    rw [Ownership.set_other _ _ (Ne.symm fromSrc)]
    exact ⟨_,held,.same _ _⟩

end Vive.Core.Reference.BankLifetime
