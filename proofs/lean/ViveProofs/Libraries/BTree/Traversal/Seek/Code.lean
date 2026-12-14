-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Start.Code
import ViveProofs.Libraries.BTree.Bound.Position

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Seek

def walkCode (path locate push : String) : List Instr :=
  [.step (.call path [] [0, 3, 6] []) 1 30,
   .step (.set 8 (.lit 0)) 2 2,
   .step (.set 9 (.reg 3)) 3 3,
   .step (.set 10 (.lit 0)) 4 4,
   .step (.set 11 (.lit 0)) 5 5,
   .step (.cmp .eq (.reg 9) (.lit 0)) 27 6,
   .step (.load 12 0 (.reg 9)) 7 29,
   .step (.bin .add 13 (.reg 9) (.lit 10)) 8 8,
   .step (.load 14 0 (.reg 13)) 9 29,
   .step (.clear 15) 10 10,
   .step (.call locate [] [0, 1, 2, 9, 12, 10, 11, 15] []) 11 29,
   .step (.scalar 16 (.wordOfBool 15)) 12 12,
   .step (.cmp .eq (.reg 16) (.lit 0)) 18 13,
   .step (.cmp .eq (.reg 4) (.lit 0)) 14 16,
   .step (.call push [] [6, 8, 9, 12, 14, 5, 10] []) 15 29,
   .jump 27,
   .step (.cmp .eq (.reg 5) (.lit 0)) 17 18,
   .step (.bin .add 10 (.reg 10) (.lit 1)) 18 18,
   .step (.select .eq 18 (.reg 5) (.lit 0) (.lit 0) (.lit 1)) 19 19,
   .step (.bin .sub 17 (.reg 10) (.reg 18)) 20 20,
   .step (.cmp .lt (.reg 17) (.reg 12)) 21 22,
   .step (.call push [] [6, 8, 9, 12, 14, 5, 17] []) 22 29,
   .step (.cmp .eq (.reg 14) (.lit 0)) 23 24,
   .jump 27,
   .step (.bin .add 19 (.reg 13) (.reg 10)) 25 25,
   .step (.load 9 0 (.reg 19)) 26 29,
   .jump 5,
   .step (.set 7 (.reg 8)) 28 28,
   .ret true,
   .step (.drop 6) 30 30,
   .ret false]

structure Walk (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) where
  path : Target p
  locate : Target p
  push : Target p
  body : Body q (walkCode path.name locate.name push.name) 12
  allocate : Body path.proc Path.code 4
  read : Locate.Layout p locate.proc k
  add : Body push.proc Push.code 4

def walk? (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) : Option (Walk p q k) := do
  let path ← target p q 0
  let locate ← target p q 10
  let push ← target p q 14
  return ⟨path,locate,push,(← body? q (walkCode path.name locate.name push.name) 12).down,
    (← body? path.proc Path.code 4).down,← Locate.inspect p locate.proc k,(← body? push.proc Push.code 4).down⟩

def code (walk side : String) : List Instr :=
  [.step (.borrow 6 0 ⟨true,[0]⟩) 1 1,
   .step (.borrow 7 0 ⟨true,[1]⟩) 2 2,
   .step (.scalar 8 (.project 0 ⟨true,[3]⟩)) 3 3,
   .step (.call walk [] [6, 7, 1, 8, 2, 3, 9, 10] []) 10 11,
   .step (.pack 4 [9, 10]) 5 5,
   .step (.set 11 (.lit 0)) 6 6,
   .step (.call side [] [6, 4, 3, 11] []) 12 12,
   .step (.set 5 (.reg 11)) 8 8,
   .ret true,
   .ret false,
   .step (.endLoans [7]) 4 4,
   .step (.endLoans [6, 7]) 9 9,
   .step (.endLoans [6]) 7 7]

structure Layout (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) where
  search : Target p
  side : Target p
  body : Body q (code search.name side.name) 6
  build : Walk p search.proc k
  step : Side.Layout p side.proc

def inspect (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) : Option (Layout p q k) := do
  let search ← target p q 3
  let side ← target p q 6
  return ⟨search,side,(← body? q (code search.name side.name) 6).down,← walk? p search.proc k,← Side.inspect p side.proc⟩

def args {v : Arena} (x : Query v) (k : Nat) (s : Option Tape) :=
  #[ref v.object,ref x.needle,word x.exclusive,word x.reverse,s.map Tape.value,stored v x.reverse k s]

def public_ {v : Arena} (x : Query v) (u : Bank) :=
  let pre := (u.set 0 (ref v.object)).set 1 (ref x.needle)
  (((pre.put 2 x.exclusive).put 3 x.reverse).set 4 none).set 5 none

def fields {v : Arena} (x : Query v) (s : Option Tape) :=
  #[ref v.table,ref v.entries,ref x.needle,reg v.root,word x.exclusive,word x.reverse,
    s.bind (·.path.slot),s.bind (fun t => reg t.used)]

def input {v : Arena} (x : Query v) (u : Bank) :=
  let pre := (((u.set 0 (ref v.table)).set 1 (ref v.entries)).set 2 (ref x.needle)).set 3 (reg v.root)
  (((pre.put 4 x.exclusive).put 5 x.reverse).set 6 none).set 7 none
def save (s : Tape) (u : Bank) := (u.set 6 s.path.slot).set 8 (reg s.used)
def stash (x : Query v) (s : Tape) (u : Bank) := save s (input x u)
def state {v : Arena} (x : Query v) (a : Nat) (s : Tape) (i : Nat) (slot : UInt64) (u : Bank) :=
  (((stash x s u).set 9 (reg a)).set 10 (reg i)).put 11 slot
def midway (x : Query v) (t : Node v a l h) (i : Nat) (s : Tape) (slot : UInt64) (u : Bank) :=
  (((state x a s i slot u).set 12 (reg t.count)).set 13 (reg (a+10))).set 14 (reg (t.child 0))

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 20

abbrev area {v : Arena} (x : Query v) (orig : Indices) := region v x.reverse orig.size

structure PreparedAt (x : Query v) (orig : Indices) (s : Tape) (k : Nat) : Prop where
  same : orig.Same s.path
  ready : (area x orig).Ready s k

abbrev Room (x : Query v) (orig : Indices) (s : Tape) (l h z : Nat) := l < h → (area x orig).space s z

structure Position (x : Query v) (orig : Indices) (s : Tape) (l h z : Nat) : Prop
    extends PreparedAt x orig s (rest x.reverse l h) where
  room : Room x orig s l h z

def End (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (orig : Indices) (k : Nat) (P : Post) :=
  ∀ s, PreparedAt x orig s k → ∀ u, PC p pol q 27 m (stash x s u) P

def Route (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (orig : Indices) (k a l h z : Nat) (P : Post) :=
  l ≤ k → k ≤ h → ∀ s, Position x orig s l h z → ∀ i slot u, PC p pol q 5 m (state x a s i slot u) P

def Descend (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (orig : Indices) (k : Nat)
    (t : Node v a l h) (z : Nat) (P : Post) :=
  ∀ i, i ≤ t.count → t.inside_ i k → ∀ s, Position x orig s (t.left i) (t.right i) (z-1) → ∀ slot u,
    PC p pol q 22 m (midway x t i s slot u) P

end Seek

end Traversal

end ViveProofs.Libraries.BTree
