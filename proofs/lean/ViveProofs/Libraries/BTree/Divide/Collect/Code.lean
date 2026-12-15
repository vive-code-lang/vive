-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Collect.Cut
import ViveProofs.Libraries.BTree.Pop.End
import ViveProofs.Libraries.BTree.Repack.Worker

namespace ViveProofs.Libraries.BTree.Divide.Collect

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

def code (pop repack restore : String) : List Instr :=
  [.step (.unpack 1 [4, 5, 6, 7, 8, 9, 10, 11]) 1 1,
   .step (.scalar 12 (.boolSet true)) 2 2,
   .step (.call repack [] [4, 6, 2, 2, 12, 7, 8] []) 3 31,
   .step (.cmp .lt (.reg 10) (.reg 2)) 4 14,
   .step (.call pop [] [0, 3, 17] []) 5 16,
   .step (.move 17 16) 6 6,
   .step (.cmp .eq (.reg 3) (.lit 0)) 7 9,
   .step (.set 18 (.reg 10)) 8 8,
   .jump 11,
   .step (.bin .sub 19 (.reg 2) (.reg 10)) 10 10,
   .step (.bin .sub 18 (.reg 19) (.lit 1)) 11 11,
   .step (.sput 5 (.reg 18) 16) 12 29,
   .step (.bin .add 10 (.reg 10) (.lit 1)) 13 13,
   .jump 3,
   .step (.pack 1 [4, 5, 6, 7, 8, 9, 10, 11]) 15 15,
   .ret true,
   .step (.cmp .eq (.reg 10) (.lit 0)) 27 17,
   .step (.bin .sub 10 (.reg 10) (.lit 1)) 18 18,
   .step (.cmp .eq (.reg 3) (.lit 0)) 19 21,
   .step (.set 13 (.reg 10)) 20 20,
   .jump 23,
   .step (.bin .sub 14 (.reg 2) (.reg 10)) 22 22,
   .step (.bin .sub 13 (.reg 14) (.lit 1)) 23 23,
   .step (.stake 5 (.reg 13) 15) 25 24,
   .jump 23,
   .step (.call restore [] [0, 15] []) 26 31,
   .jump 16,
   .step (.pack 1 [4, 5, 6, 7, 8, 9, 10, 11]) 28 28,
   .ret false,
   .step (.call restore [] [0, 16] []) 30 16,
   .jump 16,
   .step (.pack 1 [4, 5, 6, 7, 8, 9, 10, 11]) 32 32,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  pop : Target p
  repack : Target p
  restore : Target p
  end_ : Pop.End.Layout p pop.proc
  build : Repack.Layout repack.proc
  body : Body q (code pop.name repack.name restore.name) 16

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let pop ← target p q 4
  let repack ← target p q 2
  let restore ← target p q 25
  return ⟨pop,repack,restore,←Pop.End.inspect p pop.proc,←Repack.inspect repack.proc,
    (←body? q (code pop.name repack.name restore.name) 16).down⟩

variable {v : Arena}

def args (x : Entry.Needle v) (u dst : Arena) :=
  #[some u.object,some dst.object,reg (moving x).n,reg (high x).toNat]

def post (x : Entry.Needle v) (small : Arena) (m : Memory) : Post := fun ok ys after =>
  ∃ u dst, ok=true ∧ ys=args x u dst ∧ after=m ∧ Pieces x small u dst

def active (x : Entry.Needle v) (u : Arena) (w l : Indices) (stop k : Nat) (cells : Array (Option Value)) (b : Bank) :=
  let b := (((b.set 0 (some u.object)).set 1 none).set 2 (reg (moving x).n)).set 3 (reg (high x).toNat)
  let b := (((b.set 4 w.slot).set 5 (some (.indexed k cells))).set 6 l.slot).set 7 (reg 20)
  let b := (((b.set 8 (reg stop)).set 9 (reg 0)).set 10 (reg k)).set 11 (reg 0)
  b.set 17 none

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (P : Post)
    (pc : Nat) (patch : Bank → Bank) := ∀ s, At p pol q 20 pc m (patch s) P

end ViveProofs.Libraries.BTree.Divide.Collect
