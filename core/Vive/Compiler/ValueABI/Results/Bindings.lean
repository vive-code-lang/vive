-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Substitution

/-!
# Stable word identities at a program point

Each copy keeps the identity of its value. A newly computed word can
receive a fresh identity, so a later comparison refers to that exact
result even after it is copied or its original home is overwritten.
The logical valuation can be extended at the next unused index.
-/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core Reference

private def limit : Atom → Nat
  | .constant _ => 0
  | .word i | .biased i => i+1

private def through (t : Test) := max (limit t.a) (limit t.b)

private def needs : Plan → Nat
  | .skip => 0
  | .require t => through t
  | .both a b => max (needs a) (needs b)
  | .select t a b => max (through t) (max (needs a) (needs b))

private def occupiedThrough : List (Option Atom) → Nat
  | [] => 0
  | none::xs => occupiedThrough xs
  | some a::xs => max (limit a) (occupiedThrough xs)

private theorem available (hit : some a ∈ xs) : limit a ≤ occupiedThrough xs := by
  induction xs with
  | nil => cases hit
  | cons x xs ih =>
    rcases List.mem_cons.mp hit with eq | tail
    · cases eq; exact Nat.le_max_left _ _
    · have := ih tail
      cases x <;> simp only [occupiedThrough] <;> omega

private def Same (w z : Words) (n : Nat) := ∀ i < n, w i = z i

private theorem atom_agree (h : Same w z n) (bound : limit a ≤ n) : a.get w = a.get z := by
  cases a with
  | constant x => rfl
  | word i | biased i =>
    simp only [limit] at bound
    rw [Atom.get,Atom.get,h i (by omega)]

private theorem test_agree (h : Same w z n) (bound : through t ≤ n) : t.run w = t.run z := by
  unfold through at bound
  simp only [Test.run,atom_agree (a := t.a) h (by omega),atom_agree (a := t.b) h (by omega)]

private theorem plan_agree (h : Same w z n) (bound : needs p ≤ n) : p.run w = p.run z := by
  induction p with
  | skip => rfl
  | require _ => exact test_agree h bound
  | both a b l r =>
    simp only [needs] at bound
    rw [Plan.run,Plan.run,l (by omega),r (by omega)]
  | select t a b l r =>
    simp only [needs] at bound
    rw [Plan.run,Plan.run,test_agree (t := t) h (by omega),l (by omega),r (by omega)]

deriving instance DecidableEq for Plan

structure Bindings (entry : Plan) where
  homes : Homes
  plans : List Plan
  facts : Facts
  next : Nat
  input : needs entry ≤ next
  extra : ∀ p ∈ plans, needs p ≤ next
  claimed : ∀ f ∈ facts, through f.test ≤ next
  used : ∀ (i : Nat) a, homes[i]?.join = some a → limit a ≤ next

namespace Bindings
variable {entry : Plan}

def initial (entry : Plan) (homes : Homes) : Bindings entry where
  homes := homes
  plans := []
  facts := []
  next := max (needs entry) (occupiedThrough homes.toList)
  input := Nat.le_max_left _ _
  extra := by simp
  claimed := by simp
  used := by
    intro i a found
    have at_ : homes.toList[i]? = some (some a) := by
      cases loc : homes[i]? <;> simp [loc] at found
      simp [loc,found]
    exact Nat.le_trans (available (List.mem_of_getElem? at_)) (Nat.le_max_right _ _)

def put (s : Bindings entry) (i : Nat) (a : Atom) : Bindings entry where
  homes := s.homes.set! i (some a)
  plans := s.plans
  facts := s.facts
  next := max s.next (limit a)
  input := Nat.le_trans s.input (Nat.le_max_left _ _)
  extra := fun p h => Nat.le_trans (s.extra p h) (Nat.le_max_left _ _)
  claimed := fun f h => Nat.le_trans (s.claimed f h) (Nat.le_max_left _ _)
  used := by
    intro j x found
    by_cases hit : i = j
    · subst j
      by_cases inside : i < s.homes.size <;> simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,inside] at found
      cases found
      exact Nat.le_max_right _ _
    · rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne hit] at found
      exact Nat.le_trans (s.used j x found) (Nat.le_max_left _ _)

def forget (s : Bindings entry) (i : Nat) : Bindings entry where
  homes := s.homes.set! i none
  plans := s.plans
  facts := s.facts
  next := s.next
  input := s.input
  extra := s.extra
  claimed := s.claimed
  used := by
    intro j x found
    by_cases same : i = j
    · subst j
      simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self] at found
      split at found <;> cases found
    · rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne same] at found
      exact s.used j x found

def learn (s : Bindings entry) (t : Test) (b : Bool) : Bindings entry where
  homes := s.homes
  plans := s.plans
  facts := ⟨t,b⟩ :: s.facts
  next := max s.next (through t)
  input := Nat.le_trans s.input (Nat.le_max_left _ _)
  extra := fun p h => Nat.le_trans (s.extra p h) (Nat.le_max_left _ _)
  used := fun i a h => Nat.le_trans (s.used i a h) (Nat.le_max_left _ _)
  claimed := by
    intro f hit
    rcases List.mem_cons.mp hit with rfl | tail
    · exact Nat.le_max_right _ _
    · exact Nat.le_trans (s.claimed f tail) (Nat.le_max_left _ _)

def require (s : Bindings entry) (p : Plan) : Bindings entry where
  homes := s.homes
  plans := p :: s.plans
  facts := s.facts
  next := max s.next (needs p)
  input := Nat.le_trans s.input (Nat.le_max_left _ _)
  claimed := fun f h => Nat.le_trans (s.claimed f h) (Nat.le_max_left _ _)
  used := fun i a h => Nat.le_trans (s.used i a h) (Nat.le_max_left _ _)
  extra := by
    intro r mem
    rcases List.mem_cons.mp mem with rfl | past
    · exact Nat.le_max_right _ _
    · exact Nat.le_trans (s.extra r past) (Nat.le_max_left _ _)

def context (s : Bindings entry) := s.plans.foldr Plan.both entry

def fresh (s : Bindings entry) (i : Nat) := s.put i (.word s.next)

def lower (s : Bindings entry) (a : Atom) (v : Nat) :=
  if v = 0 then s else s.learn ⟨.le,.constant v.toUInt64,a⟩ true

def narrow (s : Bindings entry) (a : Atom) (b : Interval) :=
  let next := s.lower a b.lo
  if b.hi ≥ 2^64-1 then next else next.learn ⟨.le,a,.constant b.hi.toUInt64⟩ true

def bounded (s : Bindings entry) (i : Nat) (b : Interval) := (s.fresh i).narrow (.word s.next) b

def infer (s : Bindings entry) (a : Atom) : Interval := Results.infer s.context s.facts a

end Bindings

structure Known {entry : Plan} (s : Bindings entry) (slots : Slots) (w : Words) : Prop where
  env : Knows w s.homes slots
  valid : entry.run w
  path : Holds w s.facts
  extra : ∀ p ∈ s.plans, p.run w

namespace Known
variable {s : Bindings entry}

theorem initial (valid : entry.run w) (env : Knows w homes slots) :
    Known (Bindings.initial entry homes) slots w := ⟨env,valid,holds_nil,by simp [Bindings.initial]⟩

private theorem same (h : Known s slots w) (eq : Same w z s.next) : Known s slots z := by
  refine ⟨⟨h.env.size,?_⟩,?_,?_,?_⟩
  · intro i a hit
    rw [← atom_agree eq (s.used i a hit)]
    exact h.env.cell i a hit
  · rw [← plan_agree eq s.input]
    exact h.valid
  · intro f hit
    rw [← test_agree eq (s.claimed f hit)]
    exact h.path f hit
  · intro p hit
    rw [← plan_agree eq (s.extra p hit)]
    exact h.extra p hit

theorem put (h : Known s slots w) (a : Atom) :
    Known (s.put i a) (slots.set! i (some (.word (a.get w)))) w :=
  ⟨h.env.put i a,h.valid,h.path,h.extra⟩

theorem forget (h : Known s slots w) : Known (s.forget i) (slots.set! i none) w := by
  refine ⟨⟨by simp [Bindings.forget,h.env.size],?_⟩,h.valid,h.path,h.extra⟩
  intro j x found
  by_cases same : i = j
  · subst j
    simp [Bindings.forget,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self] at found
    split at found <;> cases found
  · simp only [Bindings.forget,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne same] at found ⊢
    exact h.env.cell j x found

theorem learn (h : Known s slots w) (b : t.run w = yes) : Known (s.learn t yes) slots w :=
  ⟨h.env,h.valid,holds_cons.mpr ⟨b,h.path⟩,h.extra⟩

theorem require (h : Known s slots w) (ok : p.run w) : Known (s.require p) slots w :=
  ⟨h.env,h.valid,h.path,List.forall_mem_cons.mpr ⟨ok,h.extra⟩⟩

private theorem joint {ps : List Plan} (valid : entry.run w) (h : ∀ p ∈ ps, p.run w) : (ps.foldr Plan.both entry).run w := by
  induction ps with
  | nil => exact valid
  | cons _ _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    exact Bool.and_eq_true_iff.mpr ⟨head,ih tail⟩

theorem context (h : Known s slots w) : s.context.run w := joint h.valid h.extra

theorem fresh (h : Known s slots w) (v : UInt64) :
    ∃ z, Known (s.fresh i) (slots.set! i (some (.word v))) z ∧ z s.next = v := by
  let z := fun i => if i = s.next then v else w i
  have unchanged : Same w z s.next := fun i hi => by simp [z,Nat.ne_of_lt hi]
  have assigned := (h.same unchanged).put (i := i) (.word s.next)
  exact ⟨z,by simpa [Bindings.fresh,Atom.get,z] using assigned,by simp [z]⟩

theorem infer (h : Known s slots w) (a : Atom) : (s.infer a).Covers (a.get w) :=
  infer_cover h.context h.path

private theorem lower (h : Known s slots w) (b : n ≤ (a.get w).toNat) : Known (s.lower a n) slots w := by
  unfold Bindings.lower
  split
  · exact h
  · apply h.learn
    change decide (n.toUInt64 ≤ a.get w) = true
    rw [decide_eq_true_eq,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat']
    exact Nat.le_trans (Nat.mod_le ..) b

theorem narrow (h : Known s slots w) (ok : Interval.Covers b (a.get w)) : Known (s.narrow a b) slots w := by
  have first := h.lower ok.1
  unfold Bindings.narrow
  split
  · exact first
  · apply first.learn
    change decide (a.get w ≤ b.hi.toUInt64) = true
    rw [decide_eq_true_eq,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat']
    have := ok.2
    omega

theorem bounded (h : Known s slots w) (cover : Interval.Covers b v) :
    ∃ z, Known (s.bounded i b) (slots.set! i (some (.word v))) z := by
  obtain ⟨z,exists_,value⟩ := h.fresh (i := i) v
  exact ⟨z,exists_.narrow (by simpa [Atom.get,value] using cover)⟩

end Known
end Vive.Compiler.ValueABI.Results
