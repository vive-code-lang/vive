-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Tracks
import ViveProofs.Libraries.BTree.Traversal.Bank
import ViveProofs.Libraries.BTree.Records

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Step

def code (start_ step : String) : List Instr :=
  [.step (.unpack 0 [10, 11, 12, 13, 14, 15, 16]) 1 1,
   .step (.pack 0 [10, 11, 12, 13, 14, 15, 16]) 2 2,
   .step (.borrow 3 0 ⟨false,[]⟩) 3 3,
   .step (.unpack 0 [10, 11, 12, 13, 14, 15, 16]) 4 4,
   .step (.borrow 5 3 ⟨true,[1]⟩) 5 5,
   .step (.slen 4 5) 6 6,
   .step (.drop 5) 23 23,
   .step (.cmp .eq (.reg 4) (.lit 0)) 8 10,
   .step (.pack 0 [10, 11, 12, 13, 14, 15, 16]) 9 9,
   .ret false,
   .step (.select .eq 6 (.reg 1) (.lit 0) (.reg 15) (.reg 16)) 11 11,
   .step (.select .eq 7 (.reg 1) (.lit 0) (.lit 0) (.reg 14)) 12 12,
   .step (.borrow 8 10 ⟨false,[]⟩) 13 13,
   .step (.cmp .eq (.reg 6) (.reg 7)) 14 15,
   .step (.call start_ [] [8, 12, 6, 13, 1] []) 15 24,
   .step (.call step [] [8, 12, 6, 1, 9] []) 25 26,
   .step (.stake 11 (.reg 9) 2) 17 8,
   .step (.cmp .eq (.reg 1) (.lit 0)) 18 20,
   .step (.set 15 (.reg 6)) 19 19,
   .jump 21,
   .step (.set 16 (.reg 6)) 21 21,
   .step (.pack 0 [10, 11, 12, 13, 14, 15, 16]) 22 22,
   .ret true,
   .step (.endLoans [3]) 7 7,
   .step (.endLoans [8]) 8 8,
   .step (.endLoans [8]) 16 16,
   .step (.endLoans [8]) 8 8]

structure Layout (p : Checked) (q : CheckedProc) where
  open_ : Target p
  take : Target p
  body : Body q (code open_.name take.name) 14
  spine : Spine.Layout p open_.proc
  advance : Advance.Layout p take.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 14
  let d ← target p q 15
  return ⟨t,d,(← body? q (code t.name d.name) 14).down,← Spine.inspect p t.proc,← Advance.inspect p d.proc⟩

def output (v : Arena) (x : Interval) (b : Bool) := (x.pick b).map v.pair
def args (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (item : Option Value) :=
  #[some (value v s x),word (dir b),item]
def base (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (item : Option Value) (u : Bank) :=
  ((u.set 0 (some (value v s x))).put 1 (dir b)).set 2 item
def locals (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (item : Option Value) (u : Bank) :=
  let init := ((u.set 0 none).put 1 (dir b)).set 2 item
  let io := ((init.set 10 (some v.table)).set 11 (some (.indexed x.length s.cells))).set 12 s.path.slot
  (((io.set 13 (reg v.root)).set 14 (reg (split v))).set 15 (reg s.front)).set 16 (reg s.back)
def walking (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (t : Tape) (u : Bank) :=
  (((locals v x s b none (u.set 9 none)).set 8 (ref v.table)).set 12 t.path.slot).set 6 (reg t.used)
def found (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (t : Tape) (u : Bank) :=
  ((walking v x s b t u).set 8 none).set 9 (reg (v.slot (x.rank b)))

def Effect (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (out : Cursor) :=
  if x.live then ∃ t, out = s.take b (v.slot (x.rank b)) t ∧ (zone v b).Changed (s.side b) t else out = s

def answer (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (m : Memory) : Post :=
  fun ok vals mem => ∃ out, ok = decide x.live ∧ mem = m ∧ vals = args v (x.next b) out b (output v x b) ∧
    Consuming v out (x.next b) ∧ Effect v x s b out

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (x : Interval) (s : Cursor)
    (b : Bool) (pc : Nat) (u : Bank) := At p pol q 17 pc m u (answer v x s b m)

def fields (v : Arena) (s : Cursor) (x : Interval) := (match value v s x with | .record vs => vs | _ => [])

theorem finished (g : Layout p q) (ok : Consuming v out (x.next b)) (changed : Effect v x s b out)
    (live_ : x.live) (u : Bank) : PC p pol q m v x s b 21 (locals v (x.next b) out b (some (v.pair (x.rank b))) u) := by
  let item := some (v.pair (x.rank b))
  refine Records.pack (g.body.site 21) (fields v out (x.next b)) rfl ?_
  refine At.finish (g.body.site 22) (args v (x.next b) out b item) rfl ⟨out,by simp [live_],rfl,?_,ok,changed⟩
  simp [item,output,Interval.pick,live_]

theorem spent_ (g : Layout p q) (ok : Consuming v s x) (empty : ¬x.live) (u : Bank) :
    PC p pol q m v x s b 8 (locals v x s b none u) := by
  refine Records.pack (g.body.site 8) (fields v s x) rfl ?_
  refine At.finish (g.body.site 9) (args v x s b none) rfl ⟨s,by simp [empty],rfl,?_⟩
  simp [Interval.next,Interval.pick,output,empty,Effect,ok]

end Step

end Into

end ViveProofs.Libraries.BTree
