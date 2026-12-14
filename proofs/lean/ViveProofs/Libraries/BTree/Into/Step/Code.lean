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
  [.step (.unpack 0 [9, 10, 11, 12, 13, 14, 15]) 1 1,
   .step (.borrow 4 10 ⟨false,[]⟩) 2 2,
   .step (.slen 3 4) 3 3,
   .step (.drop 4) 4 4,
   .step (.cmp .eq (.reg 3) (.lit 0)) 5 7,
   .step (.pack 0 [9, 10, 11, 12, 13, 14, 15]) 6 6,
   .ret false,
   .step (.select .eq 5 (.reg 1) (.lit 0) (.reg 14) (.reg 15)) 8 8,
   .step (.select .eq 6 (.reg 1) (.lit 0) (.lit 0) (.reg 13)) 9 9,
   .step (.borrow 7 9 ⟨false,[]⟩) 10 10,
   .step (.cmp .eq (.reg 5) (.reg 6)) 11 12,
   .step (.call start_ [] [7, 11, 5, 12, 1] []) 12 21,
   .step (.set 8 (.lit 0)) 13 13,
   .step (.call step [] [7, 11, 5, 1, 8] []) 22 23,
   .step (.stake 10 (.reg 8) 2) 15 5,
   .step (.cmp .eq (.reg 1) (.lit 0)) 16 18,
   .step (.set 14 (.reg 5)) 17 17,
   .jump 19,
   .step (.set 15 (.reg 5)) 19 19,
   .step (.pack 0 [9, 10, 11, 12, 13, 14, 15]) 20 20,
   .ret true,
   .step (.endLoans [7]) 5 5,
   .step (.endLoans [7]) 14 14,
   .step (.endLoans [7]) 5 5]

structure Layout (p : Checked) (q : CheckedProc) where
  open_ : Target p
  take : Target p
  body : Body q (code open_.name take.name) 13
  spine : Spine.Layout p open_.proc
  advance : Advance.Layout p take.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 11
  let d ← target p q 13
  return ⟨t,d,(← body? q (code t.name d.name) 13).down,← Spine.inspect p t.proc,← Advance.inspect p d.proc⟩

def output (v : Arena) (x : Interval) (b : Bool) := (x.pick b).map v.pair
def args (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (item : Option Value) :=
  #[some (value v s x),word (dir b),item]
def base (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (item : Option Value) (u : Bank) :=
  ((u.set 0 (some (value v s x))).put 1 (dir b)).set 2 item
def locals (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (item : Option Value) (u : Bank) :=
  let init := ((u.set 0 none).put 1 (dir b)).set 2 item
  let io := ((init.set 9 (some v.table)).set 10 (some (.indexed x.length s.cells))).set 11 s.path.slot
  (((io.set 12 (reg v.root)).set 13 (reg (split v))).set 14 (reg s.front)).set 15 (reg s.back)
def walking (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (t : Tape) (u : Bank) :=
  (((locals v x s b none u).set 7 (ref v.table)).set 11 t.path.slot).set 5 (reg t.used)
def found (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (t : Tape) (u : Bank) :=
  ((walking v x s b t u).set 7 none).set 8 (reg (v.slot (x.rank b)))

def Effect (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (out : Cursor) :=
  if x.live then ∃ t, out = s.take b (v.slot (x.rank b)) t ∧ (zone v b).Changed (s.side b) t else out = s

def answer (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (m : Memory) : Post :=
  fun ok vals mem => ∃ out, ok = decide x.live ∧ mem = m ∧ vals = args v (x.next b) out b (output v x b) ∧
    Consuming v out (x.next b) ∧ Effect v x s b out

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (x : Interval) (s : Cursor)
    (b : Bool) (pc : Nat) (u : Bank) := At p pol q 16 pc m u (answer v x s b m)

def fields (v : Arena) (s : Cursor) (x : Interval) := (match value v s x with | .record vs => vs | _ => [])

theorem finished (g : Layout p q) (ok : Consuming v out (x.next b)) (changed : Effect v x s b out)
    (live_ : x.live) (u : Bank) : PC p pol q m v x s b 19 (locals v (x.next b) out b (some (v.pair (x.rank b))) u) := by
  let item := some (v.pair (x.rank b))
  refine Records.pack (g.body.site 19) (fields v out (x.next b)) rfl ?_
  refine At.finish (g.body.site 20) (args v (x.next b) out b item) rfl ⟨out,by simp [live_],rfl,?_,ok,changed⟩
  simp [item,output,Interval.pick,live_]

theorem spent_ (g : Layout p q) (ok : Consuming v s x) (empty : ¬x.live) (u : Bank) :
    PC p pol q m v x s b 5 (locals v x s b none u) := by
  refine Records.pack (g.body.site 5) (fields v s x) rfl ?_
  refine At.finish (g.body.site 6) (args v x s b none) rfl ⟨s,by simp [empty],rfl,?_⟩
  simp [Interval.next,Interval.pick,output,empty,Effect,ok]

end Step

end Into

end ViveProofs.Libraries.BTree
