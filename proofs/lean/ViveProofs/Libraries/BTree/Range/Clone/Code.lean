-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Receipts
import ViveProofs.Libraries.BTree.Cursor.Replica

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace Clone

open Cursor (Replica Copied)
open Resident.KeySort.Planning (identity)
open Resident.Stable.Scratch (retire)

def code (copy empty_ : String) : List Instr :=
  [.step (.unpack 1 [12, 13, 14, 15]) 1 1,
   .step (.set 3 (.reg 14)) 2 2,
   .step (.cmp .eq (.reg 14) (.lit 0)) 3 10,
   .step (.call empty_ [] [4] []) 4 18,
   .step (.call empty_ [] [5] []) 5 17,
   .step (.set 6 (.reg 14)) 6 6,
   .step (.set 7 (.reg 15)) 7 7,
   .step (.pack 2 [4, 5, 6, 7]) 8 8,
   .step (.pack 1 [12, 13, 14, 15]) 9 9,
   .ret true,
   .step (.call copy [] [12, 8] []) 11 18,
   .step (.call copy [] [13, 9] []) 12 20,
   .step (.set 10 (.reg 14)) 13 13,
   .step (.set 11 (.reg 15)) 14 14,
   .step (.pack 2 [8, 9, 10, 11]) 15 15,
   .step (.pack 1 [12, 13, 14, 15]) 16 16,
   .ret true,
   .step (.drop 4) 18 18,
   .step (.pack 1 [12, 13, 14, 15]) 19 19,
   .ret false,
   .step (.drop 8) 21 21,
   .step (.pack 1 [12, 13, 14, 15]) 22 22,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  copy : Target p
  blank : Target p
  body : Body q (code copy.name blank.name) 13
  replica : Body copy.proc Replica.code 10
  empty_ : Body blank.proc Cursor.Empty.blank 2

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let c ← target p q 10
  let b ← target p q 3
  return ⟨c,b,(← body? q (code c.name b.name) 13).down,(← body? c.proc Replica.code 10).down,
    (← body? b.proc Cursor.Empty.blank 2).down⟩

def demand (x : Interval) (s : Paths) (b : Bool) := if x.live then (s.side b).path.size else 0
def Response (v : Arena) (x : Interval) (s : Paths) (pol : RunPolicy) (m : Memory) (t : Option Paths) (mem : Memory) :=
  Staged pol m (demand x s false) (demand x s true) t mem ∧ Formed v x t ∧
    ∀ q, t = some q → x.live → Replica s.front q.front ∧ Replica s.back q.back

theorem replicated (h : Copied a pol m (some b) mem) : Replica a b := by cases h; assumption

def args (v : Arena) (x : Interval) (s : Paths) (val : Option Paths) :=
  #[ref v.object,some (image v x s),result v x val]

def bank (v : Arena) (x : Interval) (s : Paths) :=
  let a := (Bank.empty.set 0 (ref v.object)).set 1 (some (image v x s))
  (Records.scatter a 1 [12,13,14,15] (pathFields v x s)).set 3 (reg (ticket v x false))

def post (v : Arena) (x : Interval) (s : Paths) (pol : RunPolicy) (m : Memory) : Post :=
  fun ok vals mem => ∃ out, ok = out.isSome ∧ vals = args v x s out ∧ Response v x s pol m out mem

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (x : Interval) (s : Paths)
    (i : Nat) (mem : Memory) (u : Bank) := At p pol q 16 i mem u (post v x s pol m)

variable {p : Checked} {pol : RunPolicy} {m mem : Memory} {q : CheckedProc} {v : Arena} {x : Interval} {s : Paths}
  (g : Layout p q)
include g

theorem lost (back : Bool) (r : Staged pol m (demand x s false) (demand x s true) none mem) :
    PC p pol q m v x s (if back then 21 else 18) mem (bank v x s) := by
  have claim : post v x s pol m false (args v x s none) mem := ⟨none,rfl,rfl,r,by simp [Formed],by simp⟩
  cases back
  · refine Records.pack (g.body.site 18) (pathFields v x s) rfl ?_
    exact At.finish (g.body.site 19) (args v x s none) rfl claim
  · refine Records.pack (g.body.site 21) (pathFields v x s) rfl ?_
    exact At.finish (g.body.site 22) (args v x s none) rfl claim

end Clone

end Range

end ViveProofs.Libraries.BTree
