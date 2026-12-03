-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Calls

/-! Track the words in a scoped traversal's coordinate calculation.
    Their meanings refer to the initial base and the current counter.
    Advancing the counter invalidates the derived coordinates. -/

namespace Vive.Compiler.Correspondence.Iteration.Cells
open Core Reference Frame Frame.Order

structure Request where
  first : UInt64
  count : UInt64

inductive Coordinate where
  | origin | requested | offset | logical | past | width
  deriving DecidableEq, Repr, Hashable

instance : BEq Coordinate := instBEqOfDecidableEq

def Coordinate.word (src : Request) (offset : UInt64) : Coordinate → UInt64
  | .origin => src.first
  | .requested => src.count
  | .offset => offset
  | .logical => src.first+offset
  | .past => src.first+offset+1
  | .width => 1

def Coordinate.fixed : Coordinate → Bool
  | .origin | .requested | .width => true
  | _ => false

theorem Coordinate.same (constant : x.fixed) : Coordinate.word first a x = Coordinate.word first b x := by
  cases x <;> first | rfl | contradiction

def combine : Bin → Coordinate → Coordinate → Option Coordinate
  | .add,.origin,.offset | .add,.offset,.origin => some .logical
  | .add,.logical,.width | .add,.width,.logical => some .past
  | .sub,.past,.logical => some .width
  | _,_,_ => none

theorem computed (h : combine f a b = some v) :
    f.eval (Coordinate.word base i a) (Coordinate.word base i b) = Coordinate.word base i v := by
  unfold combine at h
  split at h <;> cases h <;> first | rfl | exact UInt64.add_comm .. | skip
  change base.first+i+1-(base.first+i) = 1
  rw [UInt64.add_comm (base.first+i),UInt64.add_sub_cancel]

abbrev Facts := List (Nat × Coordinate)

def origin (base count : Nat) : Facts := [(base,.origin),(count,.requested)]

def role (counter : Nat) (state : Facts) : Arg → Option Coordinate
  | .lit v => if v = 1 then some .width else none
  | .reg j => if j = counter then some .offset else (state.find? (·.1 == j)).map Prod.snd

def current (s : Slots) (counter : Nat) := (readArg s (.reg counter)).toOption.getD 0

def Holds (script : Script) (counter : Nat) (base : Request) (s : Slots) (facts : Facts) :=
  ∀ pair ∈ facts, privateSlot script pair.1 ∧
    readArg s (.reg pair.1) = .ok (pair.2.word base (current s counter))

theorem Holds.origin (slot : privateSlot script i) (size : privateSlot script j)
    (start : readArg s (.reg i) = .ok src.first) (length : readArg s (.reg j) = .ok src.count) :
    Holds script counter src s (Cells.origin i j) := by
  simp [Holds,Cells.origin,Coordinate.word,slot,size,start,length]

private theorem Holds.found {s : Slots} (held : Holds script c first s facts)
    (known : (facts.find? (·.1 == j)).map Prod.snd = some v) :
    readArg s (.reg j) = .ok (Coordinate.word first (current s c) v) := by
  obtain ⟨p,hit,rfl⟩ := Option.map_eq_some'.mp known
  have eq : p.1 = j := by simpa using List.find?_some hit
  simpa [eq] using (held p (List.mem_of_find?_eq_some hit)).2

/-- If an operand read succeeds its recorded role determines the value. -/
theorem Holds.value (held : Holds script c first s facts) (known : role c facts x = some v)
    (read : readArg s x = .ok word) : word = Coordinate.word first (current s c) v := by
  cases x with
  | lit w =>
    simp only [role] at known
    split at known
    · cases known; cases read; assumption
    · contradiction
  | reg j =>
    simp only [role] at known
    split at known
    · subst j; cases known; simp [current,read,Coordinate.word,Except.toOption]
    · exact Except.ok.inj (read.symm.trans (held.found known))

/-- At a callback the range counter is available, so every operand
    with a recorded role is available at its predicted value. -/
theorem Holds.operand (held : Holds script c first s facts) (known : role c facts x = some v)
    (read : readArg s (.reg c) = .ok offset) : readArg s x = .ok (Coordinate.word first offset v) := by
  cases x with
  | lit w =>
    simp only [role] at known
    split at known
    · subst w; cases known; rfl
    · contradiction
  | reg j =>
    simp only [role] at known
    split at known
    · subst j; cases known; exact read
    · simpa [current,read,Except.toOption] using held.found known

def calculate (c : Nat) (facts : Facts) : Op → Option (Nat × Coordinate)
  | .set dst a => do return (dst,← role c facts a)
  | .bin f dst a b => do return (dst,← combine f (← role c facts a) (← role c facts b))
  | _ => none

private theorem calculated (got : calculate c facts op = some (dst,v)) (held : Holds script c first s facts)
    (step : Performs g d policy s op sample ok t) (bound : dst < s.size) :
    readArg t (.reg dst) = .ok (Coordinate.word first (current s c) v) := by
  unfold calculate at got
  split at got
  case h_1 dst' a =>
    cases h : role c facts a <;> simp [h] at got
    obtain ⟨rfl,rfl⟩ := got
    obtain ⟨x,read,rfl⟩ := set_index step
    rw [read_index bound,held.value h read]
  case h_2 f dst' a b =>
    cases lhs : role c facts a <;> simp [lhs] at got
    cases rhs : role c facts b <;> simp [rhs] at got
    rename_i left right
    cases formula : combine f left right <;> simp [formula] at got
    obtain ⟨rfl,rfl⟩ := got
    obtain ⟨x,y,l,r,rfl⟩ := binary_words step
    rw [read_index bound,held.value lhs l,held.value rhs r,computed formula]
  case h_3 => contradiction

def next (p : Script) (c width : Nat) (state : Facts) (op : Op) : Facts :=
  let kept := state.filter fun (slot,x) => Homes.stable op slot && (x.fixed || Homes.stable op c)
  let assigned := (calculate c state op).filter fun (slot,_) => slot < width && privateSlot p slot && Homes.stable op c
  assigned.toList ++ kept

theorem Holds.step (prior : Holds p counter base s facts) (ran : Performs g d policy s op sample ok t)
    (width : s.size = n) : Holds p counter base t (next p counter n facts op) := by
  intro ⟨slot,v⟩ seen
  obtain fresh | retained := List.mem_append.mp seen
  · simp only [Option.mem_toList,Option.mem_def,Option.filter_eq_some,Bool.and_eq_true,decide_eq_true_eq] at fresh
    obtain ⟨got,⟨fits,private_⟩,counter_⟩ := fresh
    refine ⟨private_,?_⟩
    have same : current t counter = current s counter := by rw [current,stableWord ran counter_]; rfl
    rw [same]
    exact calculated got prior ran (width.symm ▸ fits)
  · simp only [List.mem_filter,Bool.and_eq_true,Bool.or_eq_true] at retained
    obtain ⟨member,held,kept⟩ := retained
    obtain ⟨safe,read⟩ := prior _ member
    refine ⟨safe,?_⟩
    rw [stableWord ran held,read]
    rcases kept with fixed|counter_
    · rw [Coordinate.same (b := current t counter) fixed]
    · simp only [current,stableWord ran counter_]

theorem Holds.transfer (prior : Holds p counter base s facts) (ran : Performs g d policy s op sample ok t)
    (reserved : privateSlot p counter) (extra : allowed p pc op) : Holds p counter base t facts := by
  intro pair member
  obtain ⟨safe,read⟩ := prior pair member
  refine ⟨safe,?_⟩
  simp only [current,stableWord ran (privateSlot.stable reserved extra),stableWord ran (privateSlot.stable safe extra)]
  exact read

end Vive.Compiler.Correspondence.Iteration.Cells
