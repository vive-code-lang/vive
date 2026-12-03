-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Compare
import ViveProofs.Libraries.Resident.Stable.Indices

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Merge

open Stable (Indices Pair Progress Run)

def code (cmp : String) : List Instr :=
  [.step (.set 6 (.reg 3)) 1 1,
   .step (.set 7 (.reg 4)) 2 2,
   .step (.set 8 (.reg 3)) 3 3,
   .step (.set 9 (.lit 1)) 4 4,
   .step (.cmp .lt (.reg 6) (.reg 4)) 5 15,
   .step (.cmp .lt (.reg 7) (.reg 5)) 6 10,
   .step (.load 10 1 (.reg 6)) 7 22,
   .step (.load 11 1 (.reg 7)) 8 22,
   .step (.call cmp [] [0, 10, 11, 9] []) 9 22,
   .step (.cmp .le (.reg 9) (.lit 1)) 11 17,
   .step (.load 10 1 (.reg 6)) 11 22,
   .step (.store 2 (.reg 8) (.reg 10)) 12 22,
   .step (.bin .add 8 (.reg 8) (.lit 1)) 13 13,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 14 14,
   .jump 4,
   .step (.cmp .lt (.reg 7) (.reg 5)) 16 21,
   .step (.load 11 1 (.reg 7)) 17 22,
   .step (.store 2 (.reg 8) (.reg 11)) 18 22,
   .step (.bin .add 8 (.reg 8) (.lit 1)) 19 19,
   .step (.bin .add 7 (.reg 7) (.lit 1)) 20 20,
   .jump 4,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (plan : StructuralKeys.Plan) where
  cmp : Target p
  body : Body q (code cmp.name) 6
  compare : Compare.Layout p cmp.proc plan

def inspect (p : Checked) (q : CheckedProc) (plan : StructuralKeys.Plan) : Option (Layout p q plan) := do
  let c ← target p q 8
  return ⟨c,(← body? q (code c.name) 6).down,← Compare.inspect p c.proc plan⟩

def args (v : Rows) (src dst : Indices) (lo mid hi : Nat) := #[v.slot,src.slot,dst.slot,reg lo,reg mid,reg hi]

def base (v : Rows) (src dst : Indices) (lo mid hi : Nat) (s : Bank) :=
  let first := (((s.set 0 v.slot).set 1 src.slot).set 2 dst.slot).set 3 (reg lo)
  (first.set 4 (reg mid)).set 5 (reg hi)

def state (v : Rows) (src dst : Indices) (lo mid hi i j k : Nat) (s : Bank) :=
  (((base v src dst lo mid hi s).set 6 (reg i)).set 7 (reg j)).set 8 (reg k)

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 12

def result (v : Rows) (src dst : Indices) (lo mid hi : Nat) (m : Memory) : Post := fun ok out after =>
  ∃ ys, ok = true ∧ out = args v src ys lo mid hi ∧ after = m ∧
    Indices.Changed lo hi dst ys ∧ Run v.positions ys.map lo hi

theorem prior (h : PC p pol q at_ m s (result v src ys lo mid hi m)) (up : Indices.Changed lo hi dst ys) :
    PC p pol q at_ m s (result v src dst lo mid hi m) := by
  apply h.weaken
  intro ok out next r
  obtain ⟨zs,yes,eq,mem,changed,run_⟩ := r
  exact ⟨zs,yes,eq,mem,up.trans changed,run_⟩

abbrev Gathering (v : Rows) (src dst : Indices) := Progress v.positions src.map dst.map

structure Valid (v : Rows) (src : Indices) (lo mid hi : Nat) : Prop where
  below : hi ≤ v.n
  input : hi ≤ src.size
  pair : Pair v.positions src.map lo mid hi

variable {v : Rows} {src dst : Indices}

theorem Valid.sized (h : Valid v src lo mid hi) : hi < UInt64.size := Nat.lt_of_le_of_lt h.below v.sized

def More (v : Rows) (src : Indices) (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory)
    (lo mid hi k : Nat) := ∀ i j dst, hi ≤ dst.size → Gathering v src dst lo mid hi i j k → ∀ s,
      PC p pol q 4 m (state v src dst lo mid hi i j k s) (result v src dst lo mid hi m)

end Merge

end ViveProofs.Libraries.Resident.KeySort
