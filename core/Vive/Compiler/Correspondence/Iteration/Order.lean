-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ScopedTraversal
import Vive.Compiler.Correspondence.Iteration.Item

/-! The observable language of a serial half-open range. An interrupted
    iteration can be followed by a new activation of the same source
    loop, as when an outer loop takes its next lap. -/
namespace Vive.Compiler.Correspondence.Iteration

def Row.bounds (row : Row) (key : Nat) : Option (Nat × Nat) := do
  let first ← row.offsets.words[key]?
  let limit ← row.offsets.words[key+1]?
  return (first.toNat,limit.toNat)

inductive Mark where
  | selected (row : Row) (key first limit : Nat)
  | rejected (row : Row) (key : Nat)
  | begin (first limit : Nat)
  | visit (i : Nat)
  | received (i : Nat) (input : Input) (value : UInt64)
  | advance (next : Nat)
  | exhausted

inductive Cursor where
  | outside
  | test (index limit : Nat)
  | binding (index limit : Nat)
  | inside (index limit : Nat)

inductive Action : Cursor → Mark → Cursor → Prop where
  | selected (correct : Row.bounds row key = some (lo,hi)) : Action old (.selected row key lo hi) old
  | rejected (absent : Row.bounds row key = none) : Action old (.rejected row key) old
  | begin : Action old (.begin i n) (.test i n)
  | visit (before : i < n) : Action (.test i n) (.visit i) (.binding i n)
  | received (before : i < n) (correct : Input.at src i = some w) : Action (.binding i n) (.received i src w) (.inside i n)
  | advance (before : i < n) : Action (.inside i n) (.advance (i+1)) (.test (i+1) n)
  | exhausted (done : n ≤ i) : Action (.test i n) .exhausted .outside

inductive Chain : Cursor → List Mark → Cursor → Prop where
  | nil : Chain s [] s
  | cons (step : Action s a mid) (rest : Chain mid xs t) : Chain s (a::xs) t

theorem Chain.append (h : Chain s xs mid) (right : Chain mid ys t) : Chain s (xs ++ ys) t := by
  induction h with
  | nil => exact right
  | cons step _ ih => exact .cons step (ih right)

theorem Chain.split (h : Chain s (xs ++ ys) t) : ∃ mid, Chain s xs mid ∧ Chain mid ys t := by
  induction xs generalizing s with
  | nil => exact ⟨s,.nil,h⟩
  | cons a xs ih =>
    cases h with
    | cons one tail =>
      obtain ⟨mid,left,right⟩ := ih tail
      exact ⟨mid,.cons one left,right⟩

def Mark.lap : Mark → Bool
  | .visit _ | .received .. | .advance _ => true
  | _ => false

/-- A test may admit a visit before the binder receives its item. -/
inductive Moment where
  | guard | binder

def Mark.position : Moment → Mark → Option Nat
  | .guard,.visit i | .binder,.received i .. => some i
  | _,_ => none

abbrev positions (moment : Moment) (xs : List Mark) := xs.filterMap (Mark.position moment)

def Cursor.next : Moment → Cursor → Option (Nat × Nat)
  | _,.outside => none
  | _,.test i n | .binder,.binding i n => some (i,n)
  | _,.inside i n | .guard,.binding i n => some (i+1,n)

private theorem Action.position (action : Action state a next) (moment : Moment)
    (visiting : Cursor.next moment state = some (lo,hi)) (within : a.lap = true) :
    match Mark.position moment a with
    | none => Cursor.next moment next = some (lo,hi)
    | some i => i = lo ∧ i < hi ∧ Cursor.next moment next = some (i+1,hi) := by
  cases action <;> cases moment <;> simp_all [Cursor.next,Mark.position,Mark.lap]

private theorem segment (h : Chain s xs t) (visiting : Cursor.next moment s = some (lo,hi))
    (within : xs.all Mark.lap = true) :
    positions moment xs = List.range' lo (positions moment xs).length ∧
      (positions moment xs).length ≤ hi-lo ∧ Cursor.next moment t = some (lo+(positions moment xs).length,hi) := by
  induction h generalizing lo hi with
  | nil => simpa using visiting
  | @cons s a mid xs t one _ ih =>
    obtain ⟨lap,more⟩ := Bool.and_eq_true_iff.mp within
    have next := one.position moment visiting lap
    cases pos : Mark.position moment a with
    | none =>
      rw [pos] at next
      simpa only [positions,List.filterMap_cons,pos] using ih next more
    | some i =>
      rw [pos] at next
      obtain ⟨rfl,hit,next⟩ := next
      obtain ⟨order,bound,done⟩ := ih next more
      simp only [positions,List.filterMap_cons,pos,List.length_cons,List.range'_succ]
      refine ⟨congrArg (List.cons i) order,?_,?_⟩
      · change (positions moment xs).length + 1 ≤ hi-i
        omega
      · simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using done

def Mark.correct : Mark → Prop
  | .received i src w => Input.at src i = some w
  | .selected row key lo hi => row.bounds key = some (lo,hi)
  | .rejected row key => row.bounds key = none
  | _ => True

theorem Chain.correct (h : Chain s xs t) (member : a ∈ xs) : Mark.correct a := by
  induction h with
  | nil => simp at member
  | cons one _ ih =>
    cases List.mem_cons.mp member with
    | inl eq => cases eq; cases one <;> first | assumption | trivial
    | inr tail => exact ih tail

theorem Chain.received (h : Chain s xs t) (member : .received i src w ∈ xs) : Input.at src i = some w :=
  h.correct member

theorem Chain.selected (h : Chain s xs t) (member : .selected row key lo hi ∈ xs) :
    Row.bounds row key = some (lo,hi) := h.correct member

theorem Chain.rejected (h : Chain s xs t) (member : .rejected row key ∈ xs) :
    Row.bounds row key = none := h.correct member

private theorem following (h : Chain s (pre ++ .begin lo hi :: xs ++ post) t) :
    ∃ last, Chain (.test lo hi) xs last ∧ Chain last post t := by
  rw [List.append_assoc] at h
  obtain ⟨_,_,h⟩ := h.split
  cases h with
  | cons first tail => cases first; exact tail.split

/-- During one activation, any prefix has visited distinct consecutive
    indices starting at its original lower bound. This includes early
    returns, breaks and prefixes of infinite executions. -/
theorem Chain.ordered (h : Chain s (pre ++ .begin lo hi :: xs ++ post) t)
    (within : xs.all Mark.lap = true) (moment : Moment := .guard) :
    positions moment xs = List.range' lo (positions moment xs).length ∧ (positions moment xs).length ≤ hi-lo := by
  obtain ⟨_,part,_⟩ := following h
  obtain ⟨order,length,_⟩ := segment (moment := moment) (lo := lo) (hi := hi) part (by cases moment <;> rfl) within
  exact ⟨order,length⟩

/-- A guard exit has visited exactly the half-open interval, in order.
    Reversed and equal endpoints visit no indices. -/
theorem Chain.exactly (h : Chain s (pre ++ .begin lo hi :: xs ++ .exhausted :: post) t)
    (within : xs.all Mark.lap = true) (moment : Moment := .guard) : positions moment xs = List.range' lo (hi-lo) := by
  obtain ⟨_,part,rest⟩ := following h
  obtain ⟨order,length,next⟩ := segment (moment := moment) (lo := lo) (hi := hi) part (by cases moment <;> rfl) within
  cases rest with
  | cons exit_ tail =>
    cases exit_ with
    | exhausted done =>
      simp only [Cursor.next,Option.some.injEq,Prod.mk.injEq] at next
      rw [show (positions moment xs).length = hi-lo by omega] at order
      exact order

/-- The index trace of a normally exhausted serial source range is the
    serial case of the scoped traversal API at any chunk width. -/
theorem Chain.serial (h : Chain s (pre ++ .begin lo hi :: xs ++ .exhausted :: post) t)
    (within : xs.all Mark.lap = true) (width : Nat) (moment : Moment := .guard) :
    ScopedTraversal.Visits width lo (hi-lo) (positions moment xs) := by
  rw [h.exactly within moment,List.range'_eq_map_range]
  exact .serial lo (hi-lo)

end Vive.Compiler.Correspondence.Iteration
