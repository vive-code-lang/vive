-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Evolution
import Vive.Core.Reference.FrameOccupancy.Moving

namespace Vive.Core.Reference.BankLifetime
open Scheduler (epoch)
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


/-- A transfer or edit preserves the name and cursor. Every surviving
    direct owner came from the same generation, without issuance. -/
structure Carries (r : Row) (v : Option Value) (t : Row) (u : Option Value) : Prop where
  name : r.bank = t.bank
  cursor : r.next = t.next
  origin : ∀ id ys, u = some (.owner id ys) → ∃ xs, v = some (.owner id xs) ∧ epoch r = epoch t ∧ xs.size ≤ ys.size

theorem Carries.since (h : Carries r v t u) : Since r v t u :=
  ⟨h.name,Nat.le_of_eq h.cursor,fun _ _ held => .inl (h.origin _ _ held)⟩

theorem Carries.trans (a : Carries r v t u) (b : Carries t u s w) : Carries r v s w := by
  refine ⟨a.name.trans b.name,a.cursor.trans b.cursor,?_⟩
  intro id zs held
  obtain ⟨ys,mid,age,more⟩ := b.origin id _ held
  obtain ⟨xs,first,old,size⟩ := a.origin id _ mid
  exact ⟨xs,first,old.trans age,Nat.le_trans size more⟩

theorem carries (grow : Grows u v) : Carries r u r v := by
  refine ⟨rfl,rfl,?_⟩
  intro id ys held
  obtain ⟨xs,first,more⟩ := grow id _ held
  exact ⟨xs,first,rfl,more⟩

theorem Carries.same (r : Row) (u : Option Value) : Carries r u r u := carries (.same _)

def Maps (loc : Nat → Nat) (ss : Slots) (rs : Array Row) (us : Slots) (ts : Array Row) :=
  ∀ i t, ts[i]? = some t → ∃ r, rs[loc i]? = some r ∧ Carries r ss[loc i]! t us[i]!

theorem Maps.evolution (h : Maps loc ss rs us ts) (injective : ∀ i j, loc i = loc j → i = j) : Evolution ss rs us ts := by
  apply Evolution.remap loc injective
  intro i t at_
  obtain ⟨r,held,rel⟩ := h i t at_
  exact ⟨r,held,rel.since⟩

abbrev Fixed (ss : Slots) (rs : Array Row) (us : Slots) (ts : Array Row) :=
  ∀ (i : Nat) t, ts[i]? = some t → ∃ r, rs[i]? = some r ∧ Carries r ss[i]! t us[i]!

theorem Fixed.evolution (h : Fixed ss rs us ts) : Evolution ss rs us ts :=
  Maps.evolution (loc := id) h (fun _ _ e => e)

theorem Fixed.trans (a : Fixed ss rs us ts) (b : Fixed us ts vs fs) : Fixed ss rs vs fs := by
  intro i t at_
  obtain ⟨r,held,post⟩ := b i t at_
  obtain ⟨q,first,pre⟩ := a i r held
  exact ⟨q,first,pre.trans post⟩

def flip (i j k : Nat) := if k = i then j else if k = j then i else k

private theorem twice (i j k : Nat) : flip i j (flip i j k) = k := by
  unfold flip; split <;> split <;> simp_all

def swap (rs : Array Row) (i j : Nat) :=
  (rs.set! i (rs[j]?.getD (Row.empty 0))).set! j (rs[i]?.getD (Row.empty 0))

theorem flip_injective (a b : Nat) (h : flip i j a = flip i j b) : a = b := by
  simpa [twice] using congrArg (flip i j) h

theorem Maps.move (left : i < rs.size) (right : j < rs.size) :
    Maps (flip i j) ss rs ((ss.set! i none).set! j ss[i]!) (swap rs i j) := by
  intro k r held
  by_cases toDest : k = j
  · subst k
    have swap_ : flip i j j = i := by unfold flip; split <;> simp_all
    rw [swap_]
    simp [swap,Array.set!_eq_setIfInBounds,right,left] at held
    subst r
    refine ⟨_,getElem?_pos rs i left,carries ?_⟩
    exact (Grows.same _).setAt _ _
  rw [Ownership.set_other _ _ (Ne.symm toDest)]
  by_cases fromSrc : k = i
  · subst k
    simp [swap,Array.set!_eq_setIfInBounds,left,right,Ne.symm toDest] at held
    subst r
    rw [show flip i j i = j by simp [flip]]
    refine ⟨_,getElem?_pos rs j right,carries ?_⟩
    exact (show Grows ss[j]! none by simp [Grows]).setAt _ _
  · simp [swap,Array.set!_eq_setIfInBounds,Ne.symm fromSrc,Ne.symm toDest] at held
    simp only [flip,fromSrc,toDest,↓reduceIte]
    rw [Ownership.set_other _ _ (Ne.symm fromSrc)]
    exact ⟨_,held,.same _ _⟩

theorem Evolution.move (left : i < rs.size) (right : j < rs.size) :
    Evolution ss rs ((ss.set! i none).set! j ss[i]!) (swap rs i j) :=
  (Maps.move left right).evolution flip_injective

end Vive.Core.Reference.BankLifetime
