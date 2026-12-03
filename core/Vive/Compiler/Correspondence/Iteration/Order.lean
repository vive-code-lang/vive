-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ScopedTraversal

/-! The observable language of a serial half-open range. An interrupted
    iteration can be followed by a new activation of the same source
    loop, as when an outer loop takes its next lap. -/
namespace Vive.Compiler.Correspondence.Iteration

inductive Mark where
  | begin (first limit : Nat)
  | visit (i : Nat)
  | advance (next : Nat)
  | exhausted
  deriving DecidableEq, Repr

inductive Cursor where
  | outside
  | test (index limit : Nat)
  | inside (index limit : Nat)

inductive Action : Cursor → Mark → Cursor → Prop where
  | begin : Action old (.begin i n) (.test i n)
  | visit (before : i < n) : Action (.test i n) (.visit i) (.inside i n)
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
  | .visit _ | .advance _ => true
  | _ => false

def Mark.visited : Mark → Option Nat
  | .visit i => some i
  | _ => none

abbrev indices (xs : List Mark) := xs.filterMap Mark.visited

def Cursor.next : Cursor → Option (Nat × Nat)
  | .outside => none
  | .test i n => some (i,n)
  | .inside i n => some (i+1,n)

private theorem segment (h : Chain s xs t) (visiting : s.next = some (lo,hi))
    (within : xs.all Mark.lap = true) :
    indices xs = List.range' lo (indices xs).length ∧ (indices xs).length ≤ hi-lo ∧
      t.next = some (lo+(indices xs).length,hi) := by
  induction h generalizing lo hi with
  | nil => simpa using visiting
  | cons one _ ih =>
    obtain ⟨lap,more⟩ := Bool.and_eq_true_iff.mp within
    cases one with
    | begin | exhausted => contradiction
    | @visit i n hit =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj visiting)
      obtain ⟨order,bound,next⟩ := ih (lo := i+1) (hi := n) rfl more
      simp only [indices,List.filterMap_cons,Mark.visited,List.length_cons,List.range'_succ]
      refine ⟨congrArg (List.cons i) order,?_,?_⟩
      · change (indices _).length + 1 ≤ n-i
        omega
      · simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using next
    | @advance i n _ =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj visiting)
      exact ih (lo := i+1) (hi := n) rfl more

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
    (within : xs.all Mark.lap = true) :
    indices xs = List.range' lo (indices xs).length ∧ (indices xs).length ≤ hi-lo := by
  obtain ⟨_,part,_⟩ := following h
  obtain ⟨order,length,_⟩ := segment part rfl within
  exact ⟨order,length⟩

/-- A guard exit has visited exactly the half-open interval, in order.
    Reversed and equal endpoints visit no indices. -/
theorem Chain.exactly (h : Chain s (pre ++ .begin lo hi :: xs ++ .exhausted :: post) t)
    (within : xs.all Mark.lap = true) : indices xs = List.range' lo (hi-lo) := by
  obtain ⟨_,part,rest⟩ := following h
  obtain ⟨order,length,next⟩ := segment part rfl within
  cases rest with
  | cons exit_ tail =>
    cases exit_ with
    | exhausted done =>
      obtain ⟨position,bound⟩ := Prod.mk.inj (Option.some.inj next)
      rw [show (indices xs).length = hi-lo by omega] at order
      exact order

/-- The index trace of a normally exhausted serial source range is the
    serial case of the scoped traversal API at any chunk width. -/
theorem Chain.serial (h : Chain s (pre ++ .begin lo hi :: xs ++ .exhausted :: post) t)
    (within : xs.all Mark.lap = true) (width : Nat) :
    ScopedTraversal.Visits width lo (hi-lo) (indices xs) := by
  rw [h.exactly within,List.range'_eq_map_range]
  exact .serial lo (hi-lo)

end Vive.Compiler.Correspondence.Iteration
