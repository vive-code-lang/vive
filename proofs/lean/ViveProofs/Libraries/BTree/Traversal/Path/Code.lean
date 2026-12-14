-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Size
import ViveProofs.Libraries.BTree.Memory
import ViveProofs.Libraries.Resident.KeySort.Planning.Memory

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Path

open Resident.Stable.Scratch
open Resident.KeySort.Planning (identity)

def code : List Instr :=
  [.step (.set 3 (.reg 1)) 1 1,
   .step (.set 4 (.lit 0)) 2 2,
   .step (.cmp .eq (.reg 3) (.lit 0)) 10 3,
   .step (.load 5 0 (.reg 3)) 4 12,
   .step (.cmp .eq (.reg 5) (.lit 0)) 5 6,
   .jump 10,
   .step (.bin .add 4 (.reg 4) (.lit 2)) 7 7,
   .step (.bin .add 6 (.reg 3) (.lit 10)) 8 8,
   .step (.load 3 0 (.reg 6)) 9 12,
   .jump 2,
   .step (.alloc 2 (.reg 4)) 11 12,
   .ret true,
   .ret false]

def args (v : Arena) (out : Option Indices) := #[ref v.table,reg v.root,out.bind Indices.slot]
def base (v : Arena) (w : Nat) (s : Bank) := (((s.set 0 (ref v.table)).set 1 (reg v.root)).set 2 none).set 4 (reg w)
def state (v : Arena) (a w : Nat) (s : Bank) := (base v w s).set 3 (reg a)

inductive Granted (pol : RunPolicy) (m : Memory) : Nat → Option Indices → Memory → Prop where
  | empty : Granted pol m 0 (fresh m 0) (identity m)
  | full (pos : 0 < n) (use_ : permits pol m n) : Granted pol m n (fresh m n) (grant m n)
  | declined (pos : 0 < n) (refused : ¬permits pol m n) : Granted pol m n none (deny m)

theorem Granted.fresh (ok : Granted pol m n (some path) next_) : path = Resident.Stable.Scratch.fresh m n := by
  cases ok <;> rfl

theorem Granted.size (ok : Granted pol m n (some path) next_) : path.size = n := by rw [ok.fresh,size_fresh]

theorem Granted.success (ok : Granted pol m n out next_) : out.isSome = true ↔ n = 0 ∨ permits pol m n := by
  cases ok with
  | empty => exact ⟨fun _ => .inl rfl,fun _ => rfl⟩
  | full _ yes => exact ⟨fun _ => .inr yes,fun _ => rfl⟩
  | declined pos no => simp [show n ≠ 0 by omega,no]

def answer (v : Arena) (pol : RunPolicy) (m : Memory) (n : Nat) : Post := fun ok vals t =>
  ∃ out, ok = out.isSome ∧ vals = args v out ∧ Granted pol m n out t

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (n pc : Nat) (s : Bank) :=
  At p pol q 7 pc m s (answer v pol m n)
def Scan (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (n a l h z : Nat) :=
  ∀ words, words + depthWords l h z = n → ∀ s, PC p pol q m v n 3 (state v a words s)

theorem acquire (body : Body q code 4) (v : Arena) (fit : n < UInt64.size) (done : w = n) (s : Bank) :
    PC p pol q m v n 10 (base v w s) := by
  subst w
  by_cases zero_ : n = 0
  · subst n
    refine Resident.KeySort.Planning.zero (body.site 10) rfl ?_
    exact At.finish (body.site 11) (args v (fresh m 0)) rfl ⟨_,rfl,rfl,.empty⟩
  have pos := Nat.pos_of_ne_zero zero_
  refine allocate (body.site 10) rfl pos fit ?_ ?_
  · intro ok
    exact At.finish (body.site 11) (args v (fresh m n)) rfl ⟨_,rfl,rfl,.full pos ok⟩
  · intro no
    exact At.finish (body.site 12) (args v none) rfl ⟨_,rfl,rfl,.declined pos no⟩

end Path

end Traversal

end ViveProofs.Libraries.BTree
