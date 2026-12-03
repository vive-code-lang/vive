-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Liveness.Input

/-! A paired dispatch extends the liveness of its first worker and
    both continuations. Relate each extension to the original masks
    so that later overlapping joins can only add requirements. -/
namespace ViveProofs.Cost.Liveness.Joins

open Vive.Core Check.LoanLiveness
open Bits (Subset)

structure Pair where
  pc : Nat
  left : Nat
  yes : Nat
  no : Nat

def pair? (code : Array Instr) (pc : Nat) : Option Pair := do
  let .step .joinStart left _ := code[pc]! | none
  let .step _ yes no := code[left]! | none
  return ⟨pc,left,yes,no⟩

def pairs (code : Array Instr) := (List.range code.size).filterMap (pair? code)

def after (e : Edge) (bits : Nat) := without bits e.written ||| e.live

def Pair.both (p : Pair) (t : Array Nat) := t[p.left]! ||| t[p.pc]!

abbrev State := MProd (Std.HashSet Nat) (Array Nat)

def extend (info : Array Uses) (s : State) (p : Pair) : State :=
  let both := p.both s.2
  let live := s.2.set! p.left both
  let live := live.modify p.yes (· ||| after info[p.left]!.yes both)
  let live := live.modify p.no (· ||| after info[p.left]!.no both)
  ⟨s.1.insert p.left,live⟩

def chain (code : Array Instr) (info : Array Uses) (live : Array Nat) :=
  (pairs code).foldl (extend info) ⟨{},live⟩

theorem fold {α : Type} {xs : List Nat} {s : α}
    {f : (i : Nat) → i ∈ xs → α → Id (ForInStep α)} {g : α → Nat → α}
    (eq : ∀ i h a, f i h a = pure (.yield (g a i))) : forIn' (m := Id) xs s f = xs.foldl g s := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn'_cons,eq,pure_bind,List.foldl_cons]
    exact ih (fun j hj a => eq j (List.mem_cons_of_mem _ hj) a)

private def applyAt (code : Array Instr) (info : Array Uses) (s : State) (i : Nat) :=
  match pair? code i with
  | some p => extend info s p
  | none => s

private theorem folded (code info) (xs : List Nat) (s : State) :
    xs.foldl (applyAt code info) s = (xs.filterMap (pair? code)).foldl (extend info) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih => cases h : pair? code i <;> simp [applyAt,h,ih]

theorem schedule (code info live) :
    holdUntilJoin code info live = ((chain code info live).2,(chain code info live).1) := by
  simp only [holdUntilJoin,Std.Range.forIn'_eq_forIn'_range',
    Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,Id.run,pure_bind]
  rw [fold (g := applyAt code info)]
  · rw [folded,←List.range_eq_range']
    rfl
  intro i hi s
  have valid : i < code.size := by simpa using hi
  split
  · rename_i left no h
    simp only [applyAt,pair?,getElem!_pos code i valid,h]
    cases code[left]! <;> rfl
  rename_i impossible
  have none_ : pair? code i = none := by
    unfold pair?
    rw [getElem!_pos code i valid]
    split
    · rename_i l m h; exact (impossible l m h).elim
    · rfl
  simp [applyAt,none_]

theorem count (code : Array Instr) : (pairs code).length ≤ code.size := by
  simpa [pairs] using List.length_filterMap_le (pair? code) (List.range code.size)

structure Valid (n : Nat) (p : Pair) : Prop where
  pc : p.pc < n
  left : p.left < n
  yes : p.yes < n
  no : p.no < n

theorem found (g : ControlFlow.Graph code) (mem : p ∈ pairs code) : Valid code.size p := by
  obtain ⟨pc,here,eq⟩ := List.mem_filterMap.mp mem
  have at_ := List.mem_range.mp here
  have good := g.get pc at_
  unfold pair? at eq
  split at eq <;> try contradiction
  rename_i left no src
  rw [src] at good
  have bounds := g.get left good.1
  split at eq <;> try contradiction
  rename_i op yes other dst
  rw [dst] at bounds
  cases Option.some.inj eq
  exact ⟨at_,good.1,bounds.1,bounds.2⟩

private theorem first (ps : List Pair) (s : State) (i : Nat) :
    i ∈ (ps.foldl (extend info) s).1 ↔ i ∈ s.1 ∨ ∃ p ∈ ps, p.left = i := by
  induction ps generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp only [extend,Std.HashSet.mem_insert,beq_iff_eq]
    simp [or_comm,or_left_comm,or_assoc]

theorem first_iff : (holdUntilJoin code info live).2.contains i ↔ ∃ p ∈ pairs code, p.left = i := by
  rw [schedule,←Std.HashSet.mem_iff_contains]
  simp [chain,first]

theorem after_iff (e bits i) : (after e bits).testBit i ↔
    (bits.testBit i ∧ ¬e.written.testBit i) ∨ e.live.testBit i := by
  simp [after,without_iff]

private theorem after_mono (e : Edge) (h : Subset x y) : Subset (after e x) (after e y) := by
  intro i hit
  rw [after_iff] at hit ⊢
  exact hit.imp_left (fun ⟨old,keep⟩ => ⟨h i old,keep⟩)

structure More (a b : Array Nat) : Prop where
  size : b.size = a.size
  included : Backward.Included a.size a b

private theorem More.trans (x : More a b) (y : More b c) : More a c :=
  ⟨y.size.trans x.size,fun i hi => (x.included i hi).trans (y.included i (x.size.symm ▸ hi))⟩

private theorem forced (a : Array Nat) (hi : i < a.size) (sub : Subset a[i]! bits) : More a (a.set! i bits) := by
  refine ⟨by simp,fun j _ => ?_⟩
  by_cases eq : j = i
  · subst j; rw [Backward.put _ _ _ hi]; exact sub
  rw [Backward.other _ _ _ _ eq]; exact Subset.refl _

private def add (a : Array Nat) (i bits : Nat) := a.modify i (· ||| bits)

private theorem mk_add (a : Array Nat) (hi : i < a.size) (x : Nat) :
    add a i x = a.set! i (a[i]! ||| x) := by simp [Id.run,add,Array.modify,Array.modifyM,Array.set!,Array.setIfInBounds,hi,getElem!_pos a i hi]

private theorem adds (a : Array Nat) (hi : i < a.size) (x : Nat) :
    More a (add a i x) ∧ Subset x (add a i x)[i]! := by
  rw [mk_add a hi,Backward.put _ _ _ hi]
  exact ⟨forced a hi (fun j h => by simp [h]),fun j h => by simp [h]⟩

/-- The first worker and its two exits hold the combined original
    requirements after applying their respective effects. -/
structure Handoff (info : Array Uses) (p : Pair) (a b : Array Nat) : Prop where
  left : Subset (p.both a) b[p.left]!
  yes : Subset (after info[p.left]!.yes (p.both a)) b[p.yes]!
  no : Subset (after info[p.left]!.no (p.both a)) b[p.no]!

private theorem Handoff.later (h : Handoff info p a b) (v : Valid b.size p) (g : More b c) :
    Handoff info p a c :=
  ⟨h.left.trans (g.included _ v.left),h.yes.trans (g.included _ v.yes),h.no.trans (g.included _ v.no)⟩

private theorem Handoff.earlier (h : Handoff info p b c) (v : Valid a.size p) (g : More a b) :
    Handoff info p a c := by
  have both := (g.included _ v.left).union (g.included _ v.pc)
  exact ⟨both.trans h.left,(after_mono _ both).trans h.yes,(after_mono _ both).trans h.no⟩

private theorem extended (info : Array Uses) (s : State) (p : Pair) (v : Valid s.2.size p) :
    More s.2 (extend info s p).2 ∧ Handoff info p s.2 (extend info s p).2 := by
  let a := s.2
  let value := p.both a
  let yes := after info[p.left]!.yes value
  let no := after info[p.left]!.no value
  let b := a.set! p.left value
  let c := add b p.yes yes
  have put : b[p.left]! = value := Backward.put _ _ _ v.left
  have one : More a b := forced a v.left (fun i h => by simp [value,Pair.both,h])
  obtain ⟨two,send⟩ := adds b (one.size.symm ▸ v.yes) yes
  have toHere : More a c := one.trans two
  obtain ⟨three,refuse⟩ := adds c (toHere.size.symm ▸ v.no) no
  have left : Subset value (add c p.no no)[p.left]! := by
    rw [←put]
    exact (two.trans three).included _ (one.size.symm ▸ v.left)
  exact ⟨toHere.trans three,left,send.trans (three.included _ (toHere.size.symm ▸ v.yes)),refuse⟩

private theorem all (ps : List Pair) (info : Array Uses) (s : State) (v : ∀ p ∈ ps, Valid s.2.size p) :
    let final := (ps.foldl (extend info) s).2
    More s.2 final ∧ ∀ p ∈ ps, Handoff info p s.2 final := by
  induction ps generalizing s with
  | nil => exact ⟨⟨rfl,fun _ _ => Subset.refl _⟩,by simp⟩
  | cons p ps ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp v
    obtain ⟨step,sent⟩ := extended info s p ok
    obtain ⟨tail,handled⟩ := ih (extend info s p) (by rw [step.size]; exact rest)
    exact ⟨step.trans tail,List.forall_mem_cons.mpr
      ⟨sent.later (step.size.symm ▸ ok) tail,fun p hp => (handled p hp).earlier (rest _ hp) step⟩⟩

theorem extended_all (h : ControlFlow.Graph code) (info : Array Uses) (a : Array Nat) (size : a.size = code.size) :
    let b := (holdUntilJoin code info a).1
    More a b ∧ ∀ p ∈ pairs code, Handoff info p a b := by
  rw [schedule]
  exact all _ info ⟨{},a⟩ (fun _ hp => size.symm ▸ found h hp)

end ViveProofs.Cost.Liveness.Joins
