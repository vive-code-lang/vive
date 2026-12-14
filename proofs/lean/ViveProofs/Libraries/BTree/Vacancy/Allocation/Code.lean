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
  [.step (.set 5 (.lit 0)) 1 1,
   .step (.set 6 (.lit 0)) 2 2,
   .step (.set 7 (.lit 0)) 3 3,
   .step (.cmp .eq (.reg 0) (.lit 0)) 7 4,
   .step (.call count [] [0, 7] []) 5 16,
   .step (.set 6 (.lit 20)) 6 6,
   .step (.set 5 (.lit 40)) 7 7,
   .step (.alloc 2 (.reg 7)) 8 16,
   .step (.alloc 3 (.reg 0)) 9 15,
   .step (.sinit 4 (.reg 0)) 10 17,
   .step (.set 8 (.lit 0)) 11 11,
   .step (.set 9 (.lit 0)) 12 12,
   .step (.set 10 (.lit 0)) 13 13,
   .step (.pack 1 [2, 4, 3, 6, 5, 10, 9, 8]) 14 14,
   .ret true,
   .step (.drop 2) 16 16,
   .ret false,
   .step (.drop 3) 18 18,
   .jump 15]

structure Layout (p : Checked) (q : CheckedProc) where
  size : Target p
  body : Body q (code size.name) 9
  counter : Body size.proc Words.code 1

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 4
  return ⟨t,(← body? q (code t.name) 9).down,(← body? t.proc Words.code 1).down⟩

def value (m : Memory) (n : Nat) (ok : Bool) := if ok then some (image m n) else none
def args (n : Nat) (v : Option Value) := #[reg n,v]
def base (n : Nat) (u : Bank) := (u.set 0 (reg n)).set 1 none
def header (n : Nat) (u : Bank) :=
  (((base n u).set 7 (reg (Words.words n))).set 6 (reg (root (active n)))).put 5 (top (active n))
def reserved_ (m : Memory) (n : Nat) (u : Bank) :=
  (((header n u).set 2 (nodes m n).slot).set 3 (links m n).slot).set 4 (some (slots n))

def answer (pol : RunPolicy) (m : Memory) (n : Nat) : Post :=
  fun ok vals out => vals = args n (value m n ok) ∧ Receipt pol m n ok out
abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (n pc : Nat) (u : Bank) (mem : Memory) :=
  At p pol q 11 pc mem u (answer pol m n)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {n : Nat} (g : Layout p q)
include g

theorem pack (yes_ : eligible pol m n) (u : Bank) : PC p q pol m n 10 (reserved_ m n u) (slotMem m n) := by
  refine At.set (g.body.site 10) 0 rfl ?_
  refine At.set (g.body.site 11) 0 rfl ?_
  refine At.set (g.body.site 12) 0 rfl ?_
  refine Records.pack (g.body.site 13) (fields m n) rfl ?_
  exact At.finish (g.body.site 14) (args n (some (image m n))) rfl ⟨rfl,.made yes_⟩

theorem fail (no_ : Receipt pol m n false mem) (u : Bank) : PC p q pol m n 16 (base n u) mem :=
  At.finish (g.body.site 16) (args n none) rfl ⟨rfl,no_⟩

theorem acquire (size : n < UInt64.size) (enough : Words.fits n) (u : Bank) :
    PC p q pol m n 7 (header n u) m := by
  refine owner (g.body.site 7) rfl (Words.allowed enough) ?_ ?_
  · intro a
    refine owner (g.body.site 8) rfl size ?_ ?_
    · intro b
      refine table (g.body.site 9) rfl size ?_ ?_
      · intro c; exact pack g ⟨enough,a,b,c⟩ u
      · intro miss
        refine Resident.Stable.Scratch.drop (g.body.site 17) (links m n) rfl (At.jump (g.body.site 18) ?_)
        refine Resident.Stable.Scratch.drop (g.body.site 15) (nodes m n) rfl ?_
        exact At.rebase (fail g (.noSlots enough a b miss)) rfl
    · intro miss
      refine Resident.Stable.Scratch.drop (g.body.site 15) (nodes m n) rfl ?_
      exact At.rebase (fail g (.noLinks enough a miss)) rfl
  · intro miss; exact At.rebase (fail g (.noNodes enough miss)) rfl

end Allocation

end Vacancy

end ViveProofs.Libraries.BTree
