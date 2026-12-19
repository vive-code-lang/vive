-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Tracks
import ViveProofs.Libraries.BTree.Traversal.Bank
import ViveProofs.Libraries.IndexedSort.Records

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Reader

def depthSlot (back : Bool) := if back then 16 else 15

def code (prime advance : String) (b : Bool) : List Instr :=
  [.step (.unpack 0 [10, 11, 12, 13, 14, 15, 16]) 1 1,
   .step (.set 17 (.lit (dir b))) 2 2,
   .step (.pack 0 [10, 11, 12, 13, 14, 15, 16]) 3 3,
   .step (.borrow 2 0 ⟨false,[]⟩) 4 4,
   .step (.unpack 0 [10, 11, 12, 13, 14, 15, 16]) 5 5,
   .step (.borrow 4 2 ⟨true,[1]⟩) 6 6,
   .step (.slen 3 4) 7 7,
   .step (.drop 4) 21 21,
   .step (.cmp .eq (.reg 3) (.lit 0)) 9 11,
   .step (.pack 0 [10, 11, 12, 13, 14, 15, 16]) 10 10,
   .ret false,
   .step (.borrow 5 10 ⟨false,[]⟩) 12 12,
   .step (.select .eq 6 (.lit (dir b)) (.lit 0) (.lit 0) (.reg 14)) 13 13,
   .step (.set 7 (.reg (depthSlot b))) 14 14,
   .step (.cmp .eq (.reg (depthSlot b)) (.reg 6)) 15 17,
   .step (.set 8 (.reg 13)) 16 16,
   .step (.call prime [] [5, 12, depthSlot b, 8, 17] []) 17 22,
   .step (.call advance [] [5, 12, depthSlot b, 17, 9] []) 23 24,
   .step (.stake 11 (.reg 9) 1) 19 9,
   .step (.pack 0 [10, 11, 12, 13, 14, 15, 16]) 20 20,
   .ret true,
   .step (.endLoans [2]) 8 8,
   .step (.endLoans [5]) 9 9,
   .step (.endLoans [5]) 18 18,
   .step (.endLoans [5]) 9 9]

structure Layout (p : Checked) (q : CheckedProc) (b : Bool) where
  open_ : Target p
  take : Target p
  body : Body q (code open_.name take.name b) 16
  spine : Spine.Layout p open_.proc
  advance : Advance.Layout p take.proc

def inspect (p : Checked) (q : CheckedProc) (b : Bool) : Option (Layout p q b) := do
  let t ← target p q 16
  let d ← target p q 17
  return ⟨t,d,(← body? q (code t.name d.name b) 16).down,← Spine.inspect p t.proc,← Advance.inspect p d.proc⟩

def args (v : Arena) (x : Interval) (s : Cursor) (item : Option Value) := #[some (value v s x),item]

end Reader

namespace Step

open Reader

def output (v : Arena) (x : Interval) (b : Bool) := (x.pick b).map v.pair

def locals (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (item : Option Value) (u : Bank) :=
  let init := ((u.set 0 none).set 1 item).put 17 (dir b)
  let io := ((init.set 10 (some v.table)).set 11 (some (.indexed x.length s.cells))).set 12 s.path.slot
  (((io.set 13 (reg v.root)).set 14 (reg (split v))).set 15 (reg s.front)).set 16 (reg s.back)

def walking (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (t : Tape) (u : Bank) :=
  (((locals v x s b none (u.set 9 none)).set 5 (ref v.table)).set 12 t.path.slot).set (depthSlot b) (reg t.used)

def found (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (t : Tape) (u : Bank) :=
  ((walking v x s b t u).set 5 none).set 9 (reg (v.slot (x.rank b)))

def Effect (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (out : Cursor) :=
  if x.live then ∃ t, out = s.take b (v.slot (x.rank b)) t ∧ (zone v b).Changed (s.side b) t else out = s

def answer (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (m : Memory) : Post :=
  fun ok vals mem => ∃ out, ok = decide x.live ∧ mem = m ∧ vals = args v (x.next b) out (output v x b) ∧
    Consuming v out (x.next b) ∧ Effect v x s b out

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (x : Interval) (s : Cursor)
    (b : Bool) (pc : Nat) (u : Bank) := At p pol q 18 pc m u (answer v x s b m)

def fields (v : Arena) (s : Cursor) (x : Interval) := (match value v s x with | .record vs => vs | _ => [])

theorem finished (g : Layout p q b) (ok : Consuming v out (x.next b)) (changed : Effect v x s b out)
    (live_ : x.live) (u : Bank) : PC p pol q m v x s b 19 (locals v (x.next b) out b (some (v.pair (x.rank b))) u) := by
  let item := some (v.pair (x.rank b))
  refine Records.pack (g.body.site 19) (fields v out (x.next b)) rfl ?_
  refine At.finish (g.body.site 20) (args v (x.next b) out item) rfl ⟨out,by simp [live_],rfl,?_,ok,changed⟩
  simp [item,output,Interval.pick,live_]

theorem spent_ (g : Layout p q b) (ok : Consuming v s x) (empty : ¬x.live) (u : Bank) :
    PC p pol q m v x s b 9 (locals v x s b none u) := by
  refine Records.pack (g.body.site 9) (fields v s x) rfl ?_
  refine At.finish (g.body.site 10) (args v x s none) rfl ⟨s,by simp [empty],rfl,?_⟩
  simp [Interval.next,Interval.pick,output,empty,Effect,ok]

end Step

end Into

end ViveProofs.Libraries.BTree
