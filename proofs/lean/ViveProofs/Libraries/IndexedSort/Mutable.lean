-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Calls

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

namespace Mutable

/-- The byte view names its backing memory. A resident slice also carries its
    bounds and the comparator's policy after the owning buffer slot. -/
inductive Receiver where
  | view
  | slice (first : UInt64) (length : Nat) (policy : Value)

namespace Receiver

def storage : Receiver → List Nat
  | .view => [0]
  | .slice .. => [0,1,2]

def inputs : Receiver → List Nat
  | .view => [0]
  | .slice .. => [0,1,2,3]

abbrev size (r : Receiver) := r.inputs.length

def slots (r : Receiver) (x : Option Value) : Slots :=
  match r with
  | .view => #[x]
  | .slice first n _ => #[x,word first,reg n]

def args (r : Receiver) (x : Option Value) : Slots :=
  match r with
  | .view => #[x]
  | .slice _ _ policy => r.slots x ++ #[some (.reference policy)]

def bank (r : Receiver) (x : Option Value) (s : Bank) :=
  let s := s.set 0 x
  match r with
  | .view => s
  | .slice first n policy => ((s.put 1 first).set 2 (reg n)).set 3 (some (.reference policy))

end Receiver

-- Frame equalities reduce to reflexivity at either concrete prefix length.
scoped macro "slots_rfl" : term => `(by cases ‹Receiver› <;> rfl)

/-- A successful exchange changes the owning slot or the memory it names.
    The logical algorithm sees the same permutation in either case. -/
structure Range (α σ : Type) where
  root : σ → Option Value
  mem : σ → Memory
  base : Nat
  n : Nat
  limit : n + base < UInt64.size
  order : Order α
  read : σ → Sequence α
  ready : σ → Prop
  mayRefuse : Prop

namespace Range

variable (v : Range α σ)

abbrev pos (i : Nat) := i + v.base

theorem sized : v.n < UInt64.size := by have := v.limit; omega
theorem bound (h : i ≤ v.n) : v.pos i < UInt64.size := Nat.lt_of_le_of_lt (Nat.add_le_add_right h _) v.limit
theorem span (le : lo ≤ hi) : (v.pos hi).toUInt64 - (v.pos lo).toUInt64 = (hi-lo).toUInt64 := by
  rw [Library.word_sub (Nat.add_le_add_right le _)]
  congr 1
  omega

theorem index (i : Nat) : (v.pos 0).toUInt64 + i.toUInt64 = (v.pos i).toUInt64 := by simp [pos,UInt64.add_comm]
theorem distance (i : Nat) : (v.pos i).toUInt64 - (v.pos 0).toUInt64 = i.toUInt64 := by simp [pos]

theorem after (i : Nat) : (v.pos i).toUInt64 + 1 = (v.pos (i+1)).toUInt64 := by
  rw [inc,show v.pos i+1 = v.pos (i+1) by unfold pos; omega]

theorem prior (i : Nat) : (v.pos (i+1)).toUInt64 - 1 = (v.pos i).toUInt64 := by
  rw [show v.pos (i+1) = v.pos i+1 by unfold pos; omega,dec]

def cmpArgs (r : Receiver) (xs : σ) (i j : Nat) (raw : Option UInt64) :=
  r.args (v.root xs) ++ #[reg (v.pos i),reg (v.pos j),raw.map Value.word]

def swapArgs (r : Receiver) (xs : σ) (i j : Nat) :=
  r.slots (v.root xs) ++ #[reg (v.pos i),reg (v.pos j)]

def exit (fields : σ → Slots) (rule : Bool → Sequence α → Prop) : Post := fun ok out mem =>
  ∃ ys, mem = v.mem ys ∧ out = fields ys ∧ v.ready ys ∧ (ok = false → v.mayRefuse) ∧ rule ok (v.read ys)

end Range

structure Access (v : Range α σ) (r : Receiver) (cmp move : Target p) (pol : RunPolicy) : Prop where
  compare {q : CheckedProc} {s : Bank} {P : Post} {xs : σ} {n pc yes no i j x y d : Nat}
    (site : q.code[pc]? = some (.step (.call cmp.name [] (r.inputs ++ [x,y,d]) []) yes no))
    (valid : v.ready xs) (left : i < v.n) (right : j < v.n)
    (passed : gatherArgs (packed n s) (r.inputs ++ [x,y,d]) = v.cmpArgs r xs i j none)
    (received : ∀ raw : Option UInt64, gatherArgs (packed n (s.set d (raw.map Value.word)))
      (r.inputs ++ [x,y,d]) = v.cmpArgs r xs i j raw)
    (pass : ∀ raw, Three v.order (v.read xs i) (v.read xs j) raw → At p pol q n yes (v.mem xs) (s.put d raw) P)
    (fail : v.mayRefuse → At p pol q n no (v.mem xs) (s.set d none) P) :
    At p pol q n pc (v.mem xs) s P
  exchange {q : CheckedProc} {s : Bank} {P : Post} {xs : σ} {n pc yes no i j x y : Nat}
    (site : q.code[pc]? = some (.step (.call move.name [] (r.storage ++ [x,y]) []) yes no))
    (valid : v.ready xs) (left : i < v.n) (right : j < v.n)
    (passed : gatherArgs (packed n s) (r.storage ++ [x,y]) = v.swapArgs r xs i j)
    (received : ∀ ys, gatherArgs (packed n (s.set 0 (v.root ys))) (r.storage ++ [x,y]) = v.swapArgs r ys i j)
    (pass : ∀ ys, v.ready ys → v.read ys = swap (v.read xs) i j → At p pol q n yes (v.mem ys) (s.set 0 (v.root ys)) P)
    (fail : v.mayRefuse → At p pol q n no (v.mem xs) s P) :
    At p pol q n pc (v.mem xs) s P

variable {v : Range α σ} {r : Receiver}

theorem resume (target : Target p) (site : q.code[pc]? = some (.step (.call target.name [] (r.inputs ++ args) []) yes no))
    (worker : Produces p pol (Machine.frame target.proc (fields xs)) (v.mem xs) (v.exit fields rule))
    (passed : gatherArgs (packed n s) (r.inputs ++ args) = fields xs)
    (received : ∀ ys, gatherArgs (packed n (s.set 0 (v.root ys))) (r.inputs ++ args) = fields ys)
    (next : ∀ ok ys, v.ready ys ∧ (ok = false → v.mayRefuse) ∧ rule ok (v.read ys) →
      At p pol q n (if ok then yes else no) (v.mem ys) (s.set 0 (v.root ys)) P) :
    At p pol q n pc (v.mem xs) s P := by
  obtain ⟨_,ok,_,_,ran,ys,rfl,rfl,post⟩ := worker
  exact At.call target site (·.set 0 (v.root ys)) ran passed
    (restore_set (received ys) (by cases r <;> simp [Receiver.inputs])) (next ok ys post)

end Mutable

def View.mutable (v : View α) : Mutable.Range α Memory :=
  ⟨fun _ => v.slot,id,v.base,v.n,v.limit,v.order,v.read,v.ready,v.mayRefuse⟩

theorem Access.mutable (a : Access p pol h v) : Mutable.Access v.mutable .view h.cmp h.swapAt pol := by
  constructor
  · intro q s P xs n pc yes no i j x y d site valid left right passed received pass fail
    exact a.compare site valid left right passed received pass fail
  · intro q s P xs n pc yes no i j x y site valid left right passed received pass fail
    refine a.exchange site valid left right passed ?_ fail
    intro t live edit
    have next := pass t live edit
    have same := (restore_set (received t) (by simp [Mutable.Receiver.storage])).resumed.symm.trans
      (restore_keep passed).resumed
    unfold At at next
    rw [same] at next
    exact next

end ViveProofs.Libraries.IndexedSort
