-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Indices
import ViveProofs.Libraries.Resident.Stable.Comparator
import ViveProofs.Libraries.Resident.Stable.Model.Merge

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Merge

def code (cmp : String) : List Instr :=
  [.step (.set 13 (.reg 4)) 1 1,
   .step (.set 14 (.reg 5)) 2 2,
   .step (.set 15 (.reg 6)) 3 3,
   .step (.set 8 (.reg 4)) 4 4,
   .step (.set 9 (.reg 5)) 5 5,
   .step (.set 10 (.reg 4)) 6 6,
   .step (.cmp .lt (.reg 8) (.reg 5)) 7 21,
   .step (.cmp .lt (.reg 9) (.reg 6)) 8 16,
   .step (.load 11 2 (.reg 8)) 9 28,
   .step (.load 12 2 (.reg 9)) 10 28,
   .step (.call cmp [] [0, 1, 11, 12, 7] []) 11 28,
   .step (.cmp .eq (.reg 7) (.lit 2)) 14 12,
   .step (.drop 7) 13 13,
   .jump 17,
   .step (.drop 7) 15 15,
   .jump 23,
   .step (.load 11 2 (.reg 8)) 17 28,
   .step (.store 3 (.reg 10) (.reg 11)) 18 28,
   .step (.bin .add 10 (.reg 10) (.lit 1)) 19 19,
   .step (.bin .add 8 (.reg 8) (.lit 1)) 20 20,
   .jump 6,
   .step (.cmp .lt (.reg 9) (.reg 6)) 22 27,
   .step (.load 12 2 (.reg 9)) 23 28,
   .step (.store 3 (.reg 10) (.reg 12)) 24 28,
   .step (.bin .add 10 (.reg 10) (.lit 1)) 25 25,
   .step (.bin .add 9 (.reg 9) (.lit 1)) 26 26,
   .jump 6,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  cmp : Target p
  body : Body q (code cmp.name) 9
  worker : Shared.Layout p cmp.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let cmp ← target p q 10
  let body ← body? q (code cmp.name) 9
  return ⟨cmp,body.down,← Shared.read p cmp.proc⟩

abbrev ordering (w : Window) := original w.order (w.read w.initial)

def args (w : Window) (src dst : Indices) (lo mid hi : Nat) : Slots :=
  #[w.slice w.initial,w.policyRef,src.slot,dst.slot,reg lo,reg mid,reg hi]

def base (w : Window) (src dst : Indices) (lo mid hi : Nat) (s : Bank) :=
  let data := (((s.set 0 (w.slice w.initial)).set 1 w.policyRef).set 2 src.slot).set 3 dst.slot
  ((data.set 4 (reg lo)).set 5 (reg mid)).set 6 (reg hi)

def state (w : Window) (src dst : Indices) (lo mid hi i j out : Nat) (s : Bank) :=
  ((((base w src dst lo mid hi s).set 7 none).set 8 (reg i)).set 9 (reg j)).set 10 (reg out)

structure Response (w : Window) (dst zs : Indices) (lo hi : Nat) (ok : Bool) : Prop where
  changed : Indices.Changed lo hi dst zs
  run_ : ok = true → Run (ordering w) zs.map lo hi
  refused : ok = false → w.mayRefuse

def result (w : Window) (src dst : Indices) (lo mid hi : Nat) (m : Memory) : Post := fun ok out final_ =>
  ∃ ys, out = args w src ys lo mid hi ∧ final_ = m ∧ Response w dst ys lo hi ok

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 16

theorem prior (h : PC p pol q at_ m s (result w src ys lo mid hi m)) (up : Indices.Changed lo hi dst ys) :
    PC p pol q at_ m s (result w src dst lo mid hi m) := by
  apply h.weaken
  intro ok out next r
  obtain ⟨zs,eq,mem,changed,full,refuse_⟩ := r
  exact ⟨zs,eq,mem,up.trans changed,full,refuse_⟩

abbrev Gathering (w : Window) (src dst : Indices) := Progress (ordering w) src.map dst.map

structure Valid (w : Window) (src : Indices) (lo mid hi : Nat) : Prop where
  valid : w.Valid w.initial
  below : hi ≤ w.n
  input : hi ≤ src.size
  pair : Pair (ordering w) src.map lo mid hi

variable {w : Window} {src dst : Indices}

theorem Valid.sized (h : Valid w src lo mid hi) : hi < UInt64.size := Nat.lt_of_le_of_lt h.below w.sized

def More (w : Window) (src : Indices) (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory)
    (lo mid hi k : Nat) := ∀ i j dst, hi ≤ dst.size → Gathering w src dst lo mid hi i j k → ∀ s,
      PC p pol q 6 m (state w src dst lo mid hi i j k s) (result w src dst lo mid hi m)

end Merge

end ViveProofs.Libraries.Resident.Stable
