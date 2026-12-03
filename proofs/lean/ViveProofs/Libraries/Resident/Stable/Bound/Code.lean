-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Comparator
import ViveProofs.Libraries.Resident.Stable.Model.Pivot
import ViveProofs.Libraries.Resident.Stable.RunEnd.Code
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Bound

def code (cmp : String) : List Instr :=
  [.step (.set 15 (.reg 4)) 1 1,
   .step (.set 16 (.reg 5)) 2 2,
   .step (.set 17 (.reg 6)) 3 3,
   .step (.set 18 (.reg 7)) 4 4,
   .step (.set 10 (.reg 4)) 5 5,
   .step (.set 11 (.reg 5)) 6 6,
   .step (.cmp .lt (.reg 10) (.reg 11)) 7 20,
   .step (.bin .sub 13 (.reg 11) (.reg 10)) 8 8,
   .step (.bin .shr 14 (.reg 13) (.lit 1)) 9 9,
   .step (.bin .add 12 (.reg 10) (.reg 14)) 10 10,
   .step (.call cmp [] [0, 1, 2, 3, 12, 17, 9] []) 11 22,
   .step (.cmp .eq (.reg 9) (.lit 0)) 14 12,
   .step (.cmp .eq (.reg 9) (.lit 1)) 13 17,
   .step (.cmp .eq (.reg 7) (.lit 1)) 14 17,
   .step (.drop 9) 15 15,
   .step (.bin .add 10 (.reg 12) (.lit 1)) 16 16,
   .jump 6,
   .step (.drop 9) 18 18,
   .step (.set 11 (.reg 12)) 19 19,
   .jump 6,
   .step (.set 8 (.reg 10)) 21 21,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  cmp : Target p
  body : Body q (code cmp.name) 10
  child_ : Child.Layout p cmp.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 10
  return ⟨t,(← body? q (code t.name) 10).down,← Child.read p t.proc⟩

abbrev bit := RunEnd.bit

def args (w : Window) (data : Storage) (lo hi pivot : Nat) (upper : Bool) (out : Option Nat) :=
  w.childArgs data ++ #[reg lo,reg hi,reg pivot,word (bit upper),out.bind reg]

def base (w : Window) (data : Storage) (lo hi pivot : Nat) (upper : Bool) (s : Bank) :=
  let vals := (((w.child data s).set 4 (reg lo)).set 5 (reg hi)).set 6 (reg pivot)
  ((vals.put 7 (bit upper)).set 8 none).set 9 none

def state (w : Window) (data : Storage) (lo hi pivot : Nat) (upper : Bool) (l r : Nat) (s : Bank) :=
  (((base w data lo hi pivot upper s).set 10 (reg l)).set 11 (reg r)).set 17 (reg pivot)

abbrev SearchAt (w : Window) (data : Storage) (lo hi pivot : Nat) (upper : Bool) :=
  Search w.order (w.read data) (w.read data pivot) upper lo hi

def response (w : Window) (data : Storage) (lo hi pivot : Nat) (upper : Bool) : Option Nat → Prop
  | none => w.mayRefuse
  | some k => SearchAt w data lo hi pivot upper k k

def result (w : Window) (data : Storage) (lo hi pivot : Nat) (upper : Bool) (m : Memory) : Post := fun ok out next =>
  ∃ k, ok = k.isSome ∧ out = args w data lo hi pivot upper k ∧ next = m ∧ response w data lo hi pivot upper k

def passed (upper : Bool) (r : UInt64) := r = 0 ∨ (r = 1 ∧ upper = true)

theorem low (rank : Rank ord x y r) (yes : passed up r) : Below ord (!up) x y := by
  rcases yes with h | ⟨h,e⟩
  · exact ⟨rank.left.mp (by rw [h]; decide),fun _ rev => rank.right.mpr rev h⟩
  · exact ⟨rank.left.mp (by rw [h]; decide),by simp [e]⟩

theorem high (rank : Rank ord x y r) (no : ¬passed up r) : Below ord up y x := by
  have gt : r ≠ 0 := fun eq => no (.inl eq)
  refine ⟨rank.right.mp gt,fun e rev => ?_⟩
  rcases rank.values with h | h | h
  · exact gt h
  · exact no (.inr ⟨h,e⟩)
  · exact rank.left.mpr rev h

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 19

def Next (p : Checked) (pol : RunPolicy) (q : CheckedProc) (w : Window) (m : Memory) (data : Storage)
    (lo hi pivot : Nat) (up : Bool) (l r : Nat) :=
  SearchAt w data lo hi pivot up l r → ∀ s, PC p pol q 6 m (state w data lo hi pivot up l r s)
    (result w data lo hi pivot up m)

end Bound

end ViveProofs.Libraries.Resident.Stable
