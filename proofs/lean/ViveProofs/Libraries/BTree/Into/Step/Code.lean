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
  [.step (.unpack 0 [4, 5, 6, 7, 8, 9, 10]) 1 1,
   .step (.slen 11 5) 2 2,
   .step (.cmp .eq (.reg 11) (.lit 0)) 17 3,
   .step (.select .eq 12 (.reg 1) (.lit 0) (.reg 9) (.reg 10)) 4 4,
   .step (.select .eq 13 (.reg 1) (.lit 0) (.lit 0) (.reg 8)) 5 5,
   .step (.borrow 3 4 ⟨false,[]⟩) 6 6,
   .step (.cmp .eq (.reg 12) (.reg 13)) 7 8,
   .step (.call start_ [] [3, 6, 12, 7, 1] []) 8 19,
   .step (.set 14 (.lit 0)) 9 9,
   .step (.call step [] [3, 6, 12, 1, 14] []) 21 23,
   .step (.stake 5 (.reg 14) 2) 11 17,
   .step (.cmp .eq (.reg 1) (.lit 0)) 12 14,
   .step (.set 9 (.reg 12)) 13 13,
   .jump 15,
   .step (.set 10 (.reg 12)) 15 15,
   .step (.pack 0 [4, 5, 6, 7, 8, 9, 10]) 16 16,
   .ret true,
   .step (.pack 0 [4, 5, 6, 7, 8, 9, 10]) 18 18,
   .ret false,
   .step (.endLoans [3]) 20 20,
   .jump 17,
   .step (.endLoans [3]) 22 22,
   .jump 10,
   .step (.endLoans [3]) 24 24,
   .jump 17]

structure Layout (p : Checked) (q : CheckedProc) where
  open_ : Target p
  take : Target p
  body : Body q (code open_.name take.name) 12
  spine : Spine.Layout p open_.proc
  advance : Advance.Layout p take.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 7
  let d ← target p q 9
  return ⟨t,d,(← body? q (code t.name d.name) 12).down,← Spine.inspect p t.proc,← Advance.inspect p d.proc⟩

def output (v : Arena) (x : Interval) (b : Bool) := (x.pick b).map v.pair
def args (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (item : Option Value) :=
  #[some (value v s x),word (dir b),item]
def base (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (item : Option Value) (u : Bank) :=
  ((u.set 0 (some (value v s x))).put 1 (dir b)).set 2 item
def locals (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (item : Option Value) (u : Bank) :=
  let init := ((u.set 0 none).put 1 (dir b)).set 2 item
  let io := ((init.set 4 (some v.table)).set 5 (some (.indexed x.length s.cells))).set 6 s.path.slot
  (((io.set 7 (reg v.root)).set 8 (reg (split v))).set 9 (reg s.front)).set 10 (reg s.back)
def walking (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (t : Tape) (u : Bank) :=
  (((locals v x s b none u).set 3 (ref v.table)).set 6 t.path.slot).set 12 (reg t.used)
def found (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (t : Tape) (u : Bank) :=
  ((walking v x s b t u).set 3 none).set 14 (reg (v.slot (x.rank b)))

def Effect (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (out : Cursor) :=
  if x.live then ∃ t, out = s.take b (v.slot (x.rank b)) t ∧ (zone v b).Changed (s.side b) t else out = s

def answer (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (m : Memory) : Post :=
  fun ok vals mem => ∃ out, ok = decide x.live ∧ mem = m ∧ vals = args v (x.next b) out b (output v x b) ∧
    Consuming v out (x.next b) ∧ Effect v x s b out

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (x : Interval) (s : Cursor)
    (b : Bool) (pc : Nat) (u : Bank) := At p pol q 15 pc m u (answer v x s b m)

def fields (v : Arena) (s : Cursor) (x : Interval) := (match value v s x with | .record vs => vs | _ => [])

theorem finished (g : Layout p q) (ok : Consuming v out (x.next b)) (changed : Effect v x s b out)
    (live_ : x.live) (u : Bank) : PC p pol q m v x s b 15 (locals v (x.next b) out b (some (v.pair (x.rank b))) u) := by
  let item := some (v.pair (x.rank b))
  refine Records.pack (g.body.site 15) (fields v out (x.next b)) rfl ?_
  refine At.finish (g.body.site 16) (args v (x.next b) out b item) rfl ⟨out,by simp [live_],rfl,?_,ok,changed⟩
  simp [item,output,Interval.pick,live_]

theorem spent_ (g : Layout p q) (ok : Consuming v s x) (empty : ¬x.live) (u : Bank) :
    PC p pol q m v x s b 17 (locals v x s b none u) := by
  refine Records.pack (g.body.site 17) (fields v s x) rfl ?_
  refine At.finish (g.body.site 18) (args v x s b none) rfl ⟨s,by simp [empty],rfl,?_⟩
  simp [Interval.next,Interval.pick,output,empty,Effect,ok]

end Step

end Into

end ViveProofs.Libraries.BTree
