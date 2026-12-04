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
  [.step (.unpack 1 [5, 6, 7, 8]) 1 1,
   .step (.cmp .eq (.reg 7) (.lit 0)) 5 2,
   .step (.call copy [] [5, 3] []) 3 13,
   .step (.call copy [] [6, 4] []) 4 12,
   .jump 7,
   .step (.call empty_ [] [3] []) 6 13,
   .step (.call empty_ [] [4] []) 7 12,
   .step (.set 9 (.reg 7)) 8 8,
   .step (.set 10 (.reg 8)) 9 9,
   .step (.pack 2 [3, 4, 9, 10]) 10 10,
   .step (.pack 1 [5, 6, 7, 8]) 11 11,
   .ret true,
   .step (.drop 3) 13 13,
   .step (.pack 1 [5, 6, 7, 8]) 14 14,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  copy : Target p
  blank : Target p
  body : Body q (code copy.name blank.name) 8
  replica : Body copy.proc Replica.code 7
  empty_ : Body blank.proc Cursor.Empty.blank 2

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let c ← target p q 2
  let b ← target p q 5
  return ⟨c,b,(← body? q (code c.name b.name) 8).down,(← body? c.proc Replica.code 7).down,
    (← body? b.proc Cursor.Empty.blank 2).down⟩

def demand (x : Interval) (s : Paths) (b : Bool) := if x.live then (s.side b).path.size else 0
def Response (v : Arena) (x : Interval) (s : Paths) (pol : RunPolicy) (m : Memory) (t : Option Paths) (mem : Memory) :=
  Staged pol m (demand x s false) (demand x s true) t mem ∧ Formed v x t ∧
    ∀ q, t = some q → x.live → Replica s.front q.front ∧ Replica s.back q.back

theorem replicated (h : Copied a pol m (some b) mem) : Replica a b := by cases h; assumption

def args (v : Arena) (x : Interval) (s : Paths) (val : Option Paths) :=
  #[ref v.object,some (image v x s),result v x val]

def bank (v : Arena) (x : Interval) (s : Paths) :=
  (((((Bank.empty.set 0 (ref v.object)).set 5 (some s.front.value)).set 6 (some s.back.value)).set 7
    (reg (ticket v x false))).set 8 (reg (ticket v x true)))

def assembled (v : Arena) (x : Interval) (s t : Paths) :=
  ((bank v x s).set 3 (some t.front.value)).set 4 (some t.back.value)

def post (v : Arena) (x : Interval) (s : Paths) (pol : RunPolicy) (m : Memory) : Post :=
  fun ok vals mem => ∃ out, ok = out.isSome ∧ vals = args v x s out ∧ Response v x s pol m out mem

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (x : Interval) (s : Paths)
    (i : Nat) (mem : Memory) (u : Bank) := At p pol q 11 i mem u (post v x s pol m)

variable {p : Checked} {pol : RunPolicy} {m mem : Memory} {q : CheckedProc} {v : Arena} {x : Interval} {s : Paths}
  (g : Layout p q)
include g

theorem deliver (r : Response v x s pol m (some t) mem) : PC p pol q m v x s 7 mem (assembled v x s t) := by
  let val := some (image v x t)
  let done_ := ((Bank.empty.set 0 (ref v.object)).set 1 (some (image v x s))).set 2 val
  refine At.write (g.body.site 7) 9 (ticket v x false).toUInt64 rfl ?_
  refine At.write (g.body.site 8) 10 (ticket v x true).toUInt64 rfl ?_
  refine At.advance (g.body.site 9) (ok:=true) (t:=(bank v x s).set 2 val) (after:=mem) rfl ?_
  refine At.advance (g.body.site 10) (ok:=true) (t:=done_) (after:=mem) rfl ?_
  exact At.finish (g.body.site 11) (args v x s (some t)) rfl ⟨some t,rfl,rfl,r⟩

theorem lost (r : Staged pol m (demand x s false) (demand x s true) none mem) :
    PC p pol q m v x s 13 mem (bank v x s) := by
  let done_ := (Bank.empty.set 0 (ref v.object)).set 1 (some (image v x s))
  refine At.advance (g.body.site 13) (ok:=true) (t:=done_) (after:=mem) rfl ?_
  exact At.finish (g.body.site 14) (args v x s none) rfl ⟨none,rfl,rfl,r,by simp [Formed],by simp⟩

end Clone

end Range

end ViveProofs.Libraries.BTree
