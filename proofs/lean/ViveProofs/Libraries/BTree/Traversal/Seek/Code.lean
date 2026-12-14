-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Start.Code
import ViveProofs.Libraries.BTree.Probe

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Seek

def code (nodes path probe push side : String) : List Instr :=
  [.step (.call nodes [] [0, 6, 9] []) 1 1,
   .step (.call path [] [6, 9, 12] []) 2 41,
   .step (.borrow 7 0 ⟨true,[1]⟩) 3 3,
   .step (.set 13 (.lit 0)) 4 4,
   .step (.set 14 (.lit 0)) 5 5,
   .step (.cmp .eq (.reg 9) (.lit 0)) 43 6,
   .step (.load 10 6 (.reg 9)) 7 44,
   .step (.bin .add 19 (.reg 9) (.lit 10)) 8 8,
   .step (.load 11 6 (.reg 19)) 9 45,
   .step (.bin .add 15 (.reg 9) (.lit 1)) 10 10,
   .step (.set 16 (.lit 0)) 11 11,
   .step (.cmp .lt (.reg 16) (.reg 10)) 12 24,
   .step (.bin .add 17 (.reg 15) (.reg 16)) 13 13,
   .step (.call probe [] [6, 7, 1, 17, 8, 14] []) 14 46,
   .step (.drop 8) 15 15,
   .step (.cmp .eq (.reg 14) (.lit 0)) 16 18,
   .step (.bin .add 16 (.reg 16) (.lit 1)) 17 17,
   .jump 11,
   .step (.cmp .eq (.reg 14) (.lit 1)) 19 24,
   .step (.cmp .eq (.reg 2) (.lit 0)) 47 22,
   .step (.call push [] [12, 13, 9, 10, 11, 3, 16] []) 21 40,
   .jump 35,
   .step (.cmp .eq (.reg 3) (.lit 0)) 23 24,
   .step (.bin .add 16 (.reg 16) (.lit 1)) 24 24,
   .step (.cmp .eq (.reg 3) (.lit 0)) 25 28,
   .step (.cmp .lt (.reg 16) (.reg 10)) 26 31,
   .step (.call push [] [12, 13, 9, 10, 11, 3, 16] []) 27 48,
   .jump 31,
   .step (.cmp .eq (.reg 16) (.lit 0)) 31 29,
   .step (.bin .sub 18 (.reg 16) (.lit 1)) 30 30,
   .step (.call push [] [12, 13, 9, 10, 11, 3, 18] []) 31 49,
   .step (.cmp .eq (.reg 11) (.lit 0)) 50 32,
   .step (.bin .add 20 (.reg 19) (.reg 16)) 33 33,
   .step (.load 9 6 (.reg 20)) 34 51,
   .step (.cmp .eq (.reg 9) (.lit 0)) 52 6,
   .step (.pack 4 [12, 13]) 36 36,
   .step (.set 5 (.lit 0)) 37 37,
   .step (.call side [] [6, 4, 3, 5] []) 38 38,
   .step (.drop 6) 39 39,
   .ret true,
   .step (.drop 12) 41 41,
   .step (.drop 6) 42 42,
   .ret false,
   .step (.endLoans [7]) 35 35,
   .step (.endLoans [7]) 40 40,
   .step (.endLoans [7]) 40 40,
   .step (.endLoans [7]) 40 40,
   .step (.endLoans [7]) 20 20,
   .step (.endLoans [7]) 40 40,
   .step (.endLoans [7]) 40 40,
   .step (.endLoans [7]) 35 35,
   .step (.endLoans [7]) 40 40,
   .step (.endLoans [7]) 35 35]

structure Runner (p : Checked) (k : StructuralKeys.Plan) where
  probe : Target p
  push : Target p
  side : Target p
  read : Probe.Layout p probe.proc k
  add : Body push.proc Push.code 4
  step : Side.Layout p side.proc

def runner? (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) : Option (Runner p k) := do
  let probe ← target p q 13
  let push ← target p q 20
  let side ← target p q 37
  return ⟨probe,push,side,← Probe.inspect p probe.proc k,(← body? push.proc Push.code 4).down,← Side.inspect p side.proc⟩

structure Layout (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) where
  alloc : Start.Allocator p
  run_ : Runner p k
  body : Body q (code alloc.nodes.name alloc.path.name run_.probe.name run_.push.name run_.side.name) 15

def inspect (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) : Option (Layout p q k) := do
  let alloc ← Start.allocator? p q
  let r ← runner? p q k
  return ⟨alloc,r,(← body? q (code alloc.nodes.name alloc.path.name r.probe.name r.push.name r.side.name) 15).down⟩

def args {v : Arena} (x : Query v) (k : Nat) (s : Option Tape) :=
  #[ref v.object,ref x.needle,word x.exclusive,word x.reverse,s.map Tape.value,stored v x.reverse k s]

def public_ {v : Arena} (x : Query v) (u : Bank) :=
  let pre := (u.set 0 (ref v.object)).set 1 (ref x.needle)
  (((pre.put 2 x.exclusive).put 3 x.reverse).set 4 none).set 5 none

def base {v : Arena} (x : Query v) (u : Bank) := (public_ x u).set 6 (ref v.table)
def save (s : Tape) (u : Bank) := (u.set 12 s.path.slot).set 13 (reg s.used)
def stash (x : Query v) (s : Tape) (u : Bank) := save s (base x u)
def state {v : Arena} (x : Query v) (a : Nat) (s : Tape) (u : Bank) :=
  (((stash x s u).set 7 (ref v.entries)).set 8 none).set 9 (reg a)
def midway (x : Query v) (t : Node v a l h) (i : Nat) (s : Tape) (u : Bank) :=
  let node := ((state x a s u).set 10 (reg t.count)).set 11 (reg (t.child 0))
  ((node.set 19 (reg (a+10))).set 15 (reg (a+1))).set 16 (reg i)

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 21

abbrev area {v : Arena} (x : Query v) (orig : Indices) := region v x.reverse orig.size

structure PreparedAt (x : Query v) (orig : Indices) (s : Tape) (k : Nat) : Prop where
  same : orig.Same s.path
  ready : (area x orig).Ready s k

abbrev Room (x : Query v) (orig : Indices) (s : Tape) (l h z : Nat) := l < h → (area x orig).space s z

structure Position (x : Query v) (orig : Indices) (s : Tape) (l h z : Nat) : Prop
    extends PreparedAt x orig s (rest x.reverse l h) where
  room : Room x orig s l h z

def End (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (orig : Indices) (k : Nat) (P : Post) :=
  ∀ s, PreparedAt x orig s k → ∀ u, PC p pol q 35 m (stash x s u) P

def Route (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (orig : Indices) (k a l h z : Nat) (P : Post) :=
  l ≤ k → k ≤ h → ∀ s, Position x orig s l h z → ∀ u, PC p pol q 6 m (state x a s u) P

def Descend (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (orig : Indices) (k : Nat)
    (t : Node v a l h) (z : Nat) (P : Post) :=
  ∀ i, i ≤ t.count → t.inside_ i k → ∀ s, Position x orig s (t.left i) (t.right i) (z-1) → ∀ u,
    PC p pol q 31 m (midway x t i s u) P

end Seek

end Traversal

end ViveProofs.Libraries.BTree
