-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Start.Code
import ViveProofs.Libraries.BTree.Bound.Closest

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Seek

def walkCode (path closest push : String) : List Instr :=
  [.step (.call path [] [0, 3, 6] []) 1 20,
   .step (.set 8 (.lit 0)) 2 2,
   .step (.set 9 (.reg 3)) 3 3,
   .step (.cmp .eq (.reg 9) (.lit 0)) 17 4,
   .step (.clear 10) 5 5,
   .step (.clear 11) 6 6,
   .step (.clear 12) 7 7,
   .step (.clear 13) 8 8,
   .step (.call closest [] [0, 1, 2, 9, 4, 5, 10, 11, 12, 13] []) 9 19,
   .step (.cmp .eq (.reg 5) (.lit 0)) 10 12,
   .step (.set 14 (.reg 12)) 11 11,
   .jump 13,
   .step (.bin .sub 14 (.reg 12) (.lit 1)) 13 13,
   .step (.cmp .lt (.reg 14) (.reg 10)) 14 15,
   .step (.call push [] [6, 8, 9, 10, 11, 5, 14] []) 15 19,
   .step (.set 9 (.reg 13)) 16 16,
   .jump 3,
   .step (.set 7 (.reg 8)) 18 18,
   .ret true,
   .step (.drop 6) 20 20,
   .ret false]

structure Walk (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) where
  path : Target p
  closest : Target p
  push : Target p
  body : Body q (walkCode path.name closest.name push.name) 7
  allocate : Body path.proc Path.code 4
  read : Bound.Closest.Layout p closest.proc k
  add : Body push.proc Push.code 4

def walk? (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) : Option (Walk p q k) := do
  let path ← target p q 0
  let closest ← target p q 8
  let push ← target p q 14
  return ⟨path,closest,push,(← body? q (walkCode path.name closest.name push.name) 7).down,
    (← body? path.proc Path.code 4).down,← Bound.Closest.inspect p closest.proc k,(← body? push.proc Push.code 4).down⟩

def code (walk side : String) : List Instr :=
  [.step (.borrow 6 0 ⟨true,[0]⟩) 1 1,
   .step (.scalar 7 (.project 0 ⟨true,[3]⟩)) 2 2,
   .step (.borrow 8 0 ⟨true,[1]⟩) 3 3,
   .step (.call walk [] [6, 8, 1, 7, 2, 3, 9, 10] []) 10 11,
   .step (.pack 4 [9, 10]) 5 5,
   .step (.set 11 (.lit 0)) 6 6,
   .step (.call side [] [6, 4, 3, 11] []) 12 12,
   .step (.set 5 (.reg 11)) 8 8,
   .ret true,
   .ret false,
   .step (.endLoans [8]) 4 4,
   .step (.endLoans [6, 8]) 9 9,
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
def state (x : Query v) (a : Nat) (s : Tape) (u : Bank) := (stash x s u).set 9 (reg a)
def midway (x : Query v) (t : Node v a l h) (i next : Nat) (s : Tape) (u : Bank) :=
  let b := ((state x a s u).set 10 (reg t.count)).set 11 (reg (t.child 0))
  (b.set 13 (reg next)).set 14 (reg (Locate.candidate x.reverse i))

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 15

abbrev area {v : Arena} (x : Query v) (orig : Indices) := region v x.reverse orig.size

structure PreparedAt (x : Query v) (orig : Indices) (s : Tape) (k : Nat) : Prop where
  same : orig.Same s.path
  ready : (area x orig).Ready s k

abbrev Room (x : Query v) (orig : Indices) (s : Tape) (l h z : Nat) := l < h → (area x orig).space s z

structure Position (x : Query v) (orig : Indices) (s : Tape) (l h z : Nat) : Prop
    extends PreparedAt x orig s (rest x.reverse l h) where
  room : Room x orig s l h z

def End (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (orig : Indices) (k : Nat) (P : Post) :=
  ∀ s, PreparedAt x orig s k → ∀ u, PC p pol q 17 m (stash x s u) P

def Route (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (orig : Indices) (k a l h z : Nat) (P : Post) :=
  l ≤ k → k ≤ h → ∀ s, Position x orig s l h z → ∀ u, PC p pol q 3 m (state x a s u) P

def Descend (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (orig : Indices) (k : Nat)
    (t : Node v a l h) (z : Nat) (P : Post) :=
  ∀ i, i ≤ t.count → t.inside_ i k → ∀ s, Position x orig s (t.left i) (t.right i) (z-1) → ∀ u,
    PC p pol q 3 m (state x (Bound.Closest.below t i) s u) P

end Seek

end Traversal

end ViveProofs.Libraries.BTree
