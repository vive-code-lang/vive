-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Execution

/-! Symbolic values for following compiled adapters. A library proof
    supplies the interpretation of its parameters, intermediate results
    and memory states. The actual layout and calls come from the program. -/
namespace Vive.Core.Reference.Library.Adapter

structure Env (W V : Type) where
  scalar : W → UInt64
  object : V → Value
  policy : RunPolicy
  memory : Nat → Memory
  units : Nat := 0
  saved : Slots := #[]

inductive Number (W : Type) where
  | lit (n : UInt64)
  | ref (name : W)
  deriving DecidableEq, Inhabited, Repr

inductive Symbol (W V : Type) where
  | vacant
  | word (n : Number W)
  | object (name : V)
  | saved (slot : Nat)
  deriving DecidableEq, Inhabited, Repr

abbrev Template (W V : Type) := Array (Symbol W V)

variable {W V : Type}

def Env.number (e : Env W V) : Number W → UInt64
  | .lit n => n
  | .ref w => e.scalar w

def Env.value (e : Env W V) : Symbol W V → Option Value
  | .vacant => none
  | .word n => word (e.number n)
  | .object v => some (e.object v)
  | .saved i => e.saved[i]!

def Env.slots (e : Env W V) (s : Template W V) : Slots := s.map e.value

theorem Env.read (e : Env W V) (s : Template W V) (i : Nat) :
    (e.slots s)[i]! = e.value s[i]! := by
  simp only [slots,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_map]
  cases s[i]? <;> rfl

theorem Env.put (e : Env W V) (s : Template W V) (i : Nat) (v : Symbol W V) :
    e.slots (s.set! i v) = (e.slots s).set! i (e.value v) := by
  simp [slots,Array.set!_eq_setIfInBounds]

def Template.number? (s : Template W V) : Arg → Option (Number W)
  | .lit n => some (.lit n)
  | .reg i => match s[i]? with
    | some (.word n) => some n
    | _ => none

def Template.object? (s : Template W V) (i : Nat) : Option V :=
  match s[i]? with
  | some (.object v) => some v
  | _ => none

theorem Env.arg {s : Template W V} (e : Env W V) (h : s.number? a = some n) :
    readArg (e.slots s) a = .ok (e.number n) := by
  cases a with
  | lit v => cases h; rfl
  | reg i =>
    simp only [Template.number?] at h
    split at h
    · rename_i n hit
      cases h
      simp [readArg,liveAt,slots,Array.getElem?_map,hit,Env.value,bind,Except.bind,pure,Except.pure]
    · contradiction

theorem Env.held {s : Template W V} (e : Env W V) (h : s.object? i = some o) :
    liveAt (e.slots s) i = .ok (e.object o) := by
  unfold Template.object? at h
  split at h
  · rename_i v hit
    cases h
    simp [liveAt,slots,Array.getElem?_map,hit,Env.value]
  · contradiction

theorem Env.live {s : Template W V} (e : Env W V) (h : s[i]? = some v) (some_ : e.value v = some x) :
    liveAt (e.slots s) i = .ok x := by simp [liveAt,slots,Array.getElem?_map,h,some_]

def Template.enter (s : Template W V) (n : Nat) := s ++ Array.replicate n .vacant

theorem Env.enter (e : Env W V) (s : Template W V) (vacant : VacantLocals q n) :
    e.slots (s.enter n) = entrySlots q (e.slots s) := by
  rw [entry_vacant_locals vacant]
  simp [slots,Template.enter,value]

def Template.gather (s : Template W V) (args : List Nat) : Template W V :=
  (args.map fun i => s[i]!).toArray

theorem Env.args (e : Env W V) (s : Template W V) (args : List Nat) :
    e.slots (s.gather args) = (args.map fun i => (e.slots s)[i]!).toArray := by
  simp only [Env.read,Template.gather]
  simp [slots,List.map_map,Function.comp_def]

def Template.clear (s : Template W V) (args : List Nat) :=
  args.foldl (fun slots i => slots.set! i .vacant) s

theorem Env.clear (e : Env W V) (s : Template W V) (args : List Nat) :
    e.slots (s.clear args) = moveArgs (e.slots s) args := by
  induction args generalizing s with
  | nil => rfl
  | cons i rest ih =>
    change e.slots (Template.clear _ rest) = moveArgs _ rest
    rw [ih,put]
    rfl

def Template.restore (s : Template W V) (args : List Nat) (out : Template W V) :=
  args.zipIdx.foldl (fun ss (i,j) => ss.set! i out[j]!) (s.clear args)

theorem Env.restore_slots (e : Env W V) (s out : Template W V) (args : List Nat)
    (values : ∀ k < args.length, returned[k]! = (e.slots out)[k]!) :
    e.slots (s.restore args out) = restoreArgs (moveArgs (e.slots s) args) args returned := by
  have slots (ss : Template W V) (is : List Nat) (k : Nat) (h : k + is.length ≤ args.length) :
      e.slots ((is.zipIdx k).foldl (fun t (i,j) => t.set! i out[j]!) ss) =
        (is.zipIdx k).foldl (fun t (i,j) => t.set! i returned[j]!) (e.slots ss) := by
    induction is generalizing ss k with
    | nil => rfl
    | cons i is ih =>
      simp only [List.zipIdx_cons,List.foldl_cons]
      rw [ih _ _ (by simp at h; omega),put,values k (by simp at h; omega),Env.read]
  rw [Template.restore,slots _ args 0 (by simp),clear]
  rfl

theorem Env.restore (e : Env W V) (s out : Template W V) (args : List Nat) (enough : args.length ≤ out.size)
    (values : Prefix (e.slots out) returned) :
    e.slots (s.restore args out) = restoreArgs (moveArgs (e.slots s) args) args returned := by
  exact e.restore_slots s out args (fun k h => values.read k (by simp [Env.slots]; omega))

theorem Env.truncate (e : Env W V) {s t : Template W V} (h : t.toList.take s.size = s.toList)
    (values : Prefix (e.slots t) returned) : Prefix (e.slots s) returned := by
  have le : s.size ≤ t.size := by have eq := congrArg List.length h; simp at eq; omega
  unfold Prefix at values ⊢
  have h' := congrArg (List.take s.size) values
  simp only [Env.slots,Array.size_map,Array.toList_map,List.take_take,Nat.min_eq_left le] at h' ⊢
  rw [h',←List.map_take,h]
end Vive.Core.Reference.Library.Adapter
