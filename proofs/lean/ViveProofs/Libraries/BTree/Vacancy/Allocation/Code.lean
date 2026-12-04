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
  [.step (.set 11 (.reg 0)) 1 1,
   .step (.set 5 (.lit 0)) 2 2,
   .step (.set 6 (.lit 0)) 3 3,
   .step (.set 7 (.lit 0)) 4 4,
   .step (.cmp .eq (.reg 0) (.lit 0)) 8 5,
   .step (.call count [] [11, 7] []) 6 11,
   .step (.set 6 (.lit 20)) 7 7,
   .step (.set 5 (.lit 40)) 8 8,
   .step (.alloc 2 (.reg 7)) 9 11,
   .jump 12,
   .step (.drop 2) 11 11,
   .ret false,
   .step (.alloc 3 (.reg 11)) 13 10,
   .jump 16,
   .step (.drop 3) 15 15,
   .jump 10,
   .step (.sinit 4 (.reg 11)) 17 14,
   .step (.set 8 (.lit 0)) 18 18,
   .step (.set 9 (.lit 0)) 19 19,
   .step (.set 10 (.lit 0)) 20 20,
   .step (.pack 1 [2, 4, 3, 6, 5, 10, 9, 8]) 21 21,
   .ret true]

structure Layout (p : Checked) (q : CheckedProc) where
  size : Target p
  body : Body q (code size.name) 10
  counter : Body size.proc Words.code 1

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 5
  return ⟨t,(← body? q (code t.name) 10).down,(← body? t.proc Words.code 1).down⟩

def value (m : Memory) (n : Nat) (ok : Bool) := if ok then some (image m n) else none
def args (n : Nat) (v : Option Value) := #[reg n,v]
def base (n : Nat) (u : Bank) := (u.set 0 (reg n)).set 1 none
def header (n : Nat) (u : Bank) :=
  ((((base n u).set 11 (reg n)).set 7 (reg (Words.words n))).set 6 (reg (root (active n)))).put 5 (top (active n))
def reserved_ (m : Memory) (n : Nat) (u : Bank) :=
  (((header n u).set 2 (nodes m n).slot).set 3 (links m n).slot).set 4 (some (slots n))

def answer (pol : RunPolicy) (m : Memory) (n : Nat) : Post :=
  fun ok vals out => vals = args n (value m n ok) ∧ Receipt pol m n ok out
abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (n pc : Nat) (u : Bank) (mem : Memory) :=
  At p pol q 12 pc mem u (answer pol m n)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {n : Nat} (g : Layout p q)
include g

theorem pack (yes_ : eligible pol m n) (u : Bank) : PC p q pol m n 17 (reserved_ m n u) (slotMem m n) := by
  refine At.write (g.body.site 17) 8 0 rfl ?_
  refine At.write (g.body.site 18) 9 0 rfl ?_
  refine At.write (g.body.site 19) 10 0 rfl ?_
  refine Records.pack (g.body.site 20) (fields m n) rfl ?_
  exact At.finish (g.body.site 21) (args n (some (image m n))) rfl ⟨rfl,.made yes_⟩

theorem fail (no_ : Receipt pol m n false mem) (u : Bank) : PC p q pol m n 11 (base n u) mem :=
  At.finish (g.body.site 11) (args n none) rfl ⟨rfl,no_⟩

theorem acquire (size : n < UInt64.size) (enough : Words.fits n) (u : Bank) :
    PC p q pol m n 8 (header n u) m := by
  refine owner (g.body.site 8) rfl (Words.allowed enough) ?_ ?_
  · intro a
    refine At.jump (g.body.site 9) (owner (g.body.site 12) rfl size ?_ ?_)
    · intro b
      refine At.jump (g.body.site 13) (table (g.body.site 16) rfl size ?_ ?_)
      · intro c; exact pack g ⟨enough,a,b,c⟩ u
      · intro miss
        refine Resident.Stable.Scratch.drop (g.body.site 14) (links m n) rfl (At.jump (g.body.site 15) ?_)
        refine Resident.Stable.Scratch.drop (g.body.site 10) (nodes m n) rfl ?_
        exact At.rebase (fail g (.noSlots enough a b miss)) rfl
    · intro miss
      refine Resident.Stable.Scratch.drop (g.body.site 10) (nodes m n) rfl ?_
      exact At.rebase (fail g (.noLinks enough a miss)) rfl
  · intro miss; exact At.rebase (fail g (.noNodes enough miss)) rfl

end Allocation

end Vacancy

end ViveProofs.Libraries.BTree
