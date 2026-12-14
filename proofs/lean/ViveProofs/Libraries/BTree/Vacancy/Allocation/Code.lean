-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Vacancy.Allocation

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Vacancy

open Resident.Stable (Indices)
open Resident.Stable.Scratch (fresh permits grant deny size_fresh retire)
open Resident.KeySort.Planning (identity)
open Traversal

namespace Allocation

def code (count : String) : List Instr :=
  [.step (.set 2 (.lit 0)) 1 1,
   .step (.set 3 (.lit 0)) 2 2,
   .step (.set 4 (.lit 0)) 3 3,
   .step (.cmp .eq (.reg 0) (.lit 0)) 8 4,
   .step (.call count [] [0, 5] []) 5 17,
   .step (.set 4 (.reg 5)) 6 6,
   .step (.set 3 (.lit 20)) 7 7,
   .step (.set 2 (.lit 40)) 8 8,
   .step (.alloc 6 (.reg 4)) 9 17,
   .step (.alloc 7 (.reg 0)) 10 16,
   .step (.sinit 8 (.reg 0)) 11 18,
   .step (.set 9 (.lit 0)) 12 12,
   .step (.set 10 (.lit 0)) 13 13,
   .step (.set 11 (.lit 0)) 14 14,
   .step (.pack 1 [6, 8, 7, 3, 2, 11, 10, 9]) 15 15,
   .ret true,
   .step (.drop 6) 17 17,
   .ret false,
   .step (.drop 7) 19 19,
   .jump 16]

structure Layout (p : Checked) (q : CheckedProc) where
  size : Target p
  body : Body q (code size.name) 10
  counter : Body size.proc Words.code 2

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 4
  return ⟨t,(← body? q (code t.name) 10).down,(← body? t.proc Words.code 2).down⟩

def value (m : Memory) (n : Nat) (ok : Bool) := if ok then some (image m n) else none
def args (n : Nat) (v : Option Value) := #[reg n,v]
def base (n : Nat) (u : Bank) := (u.set 0 (reg n)).set 1 none
def header (n : Nat) (u : Bank) :=
  (((base n u).set 4 (reg (Words.words n))).set 3 (reg (root (active n)))).put 2 (top (active n))
def reserved_ (m : Memory) (n : Nat) (u : Bank) :=
  (((header n u).set 6 (nodes m n).slot).set 7 (links m n).slot).set 8 (some (slots n))

def answer (pol : RunPolicy) (m : Memory) (n : Nat) : Post :=
  fun ok vals out => vals = args n (value m n ok) ∧ Receipt pol m n ok out
abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (n pc : Nat) (u : Bank) (mem : Memory) :=
  At p pol q 12 pc mem u (answer pol m n)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {n : Nat} (g : Layout p q)
include g

theorem pack (yes_ : eligible pol m n) (u : Bank) : PC p q pol m n 11 (reserved_ m n u) (slotMem m n) := by
  refine At.set (g.body.site 11) 0 rfl ?_
  refine At.set (g.body.site 12) 0 rfl ?_
  refine At.set (g.body.site 13) 0 rfl ?_
  refine Records.pack (g.body.site 14) (fields m n) rfl ?_
  exact At.finish (g.body.site 15) (args n (some (image m n))) rfl ⟨rfl,.made yes_⟩

theorem fail (no_ : Receipt pol m n false mem) (u : Bank) : PC p q pol m n 17 (base n u) mem :=
  At.finish (g.body.site 17) (args n none) rfl ⟨rfl,no_⟩

theorem acquire (size : n < UInt64.size) (enough : Words.fits n) (u : Bank) :
    PC p q pol m n 8 (header n u) m := by
  refine owner (g.body.site 8) rfl (Words.allowed enough) ?_ ?_
  · intro a
    refine owner (g.body.site 9) rfl size ?_ ?_
    · intro b
      refine table (g.body.site 10) rfl size ?_ ?_
      · intro c; exact pack g ⟨enough,a,b,c⟩ u
      · intro miss
        refine Resident.Stable.Scratch.drop (g.body.site 18) (links m n) rfl (At.jump (g.body.site 19) ?_)
        refine Resident.Stable.Scratch.drop (g.body.site 16) (nodes m n) rfl ?_
        exact At.rebase (fail g (.noSlots enough a b miss)) rfl
    · intro miss
      refine Resident.Stable.Scratch.drop (g.body.site 16) (nodes m n) rfl ?_
      exact At.rebase (fail g (.noLinks enough a miss)) rfl
  · intro miss; exact At.rebase (fail g (.noNodes enough miss)) rfl

end Allocation

end Vacancy

end ViveProofs.Libraries.BTree
