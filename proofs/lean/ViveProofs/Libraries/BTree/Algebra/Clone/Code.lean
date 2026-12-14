-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Create.Code
import ViveProofs.Libraries.BTree.Algebra.Side.Clone

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Clone

def code (copy : String) : List Instr :=
  [.step (.unpack 2 [4, 5, 6, 7, 8]) 1 1,
   .step (.call copy [] [0, 4, 6, 9] []) 2 10,
   .step (.call copy [] [1, 5, 6, 10] []) 3 12,
   .step (.set 11 (.reg 6)) 4 4,
   .step (.set 12 (.reg 7)) 5 5,
   .step (.set 13 (.reg 8)) 6 6,
   .step (.pack 14 [9, 10, 11, 12, 13]) 7 7,
   .step (.move 14 3) 8 8,
   .step (.pack 2 [4, 5, 6, 7, 8]) 9 9,
   .ret true,
   .step (.pack 2 [4, 5, 6, 7, 8]) 11 11,
   .ret false,
   .step (.drop 9) 13 13,
   .jump 10]

abbrev Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  Delegate p q code 11 (fun proc => Side.Clone.Layout p proc key)
def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) :=
  delegate p q 1 code 11 (fun proc => Side.Clone.inspect p proc key)

open Side.Clone (pos need)

def empty_ (s : State) := decide (s.mode = .done)
def arm (v : Arena) (a : Arm) (blank : Bool) (d : Tape) := Arm.mk (pos v a blank) d a.n
def cursor (t : Trees) (s : State) (blank : Bool) (x y : Tape) :=
  State.mk s.mode (arm t.a s.a blank x) (arm t.b s.b blank y)

theorem renew (h : Good t c) (cond : blank = true → c.mode = .done)
    (l : Prepared t.a 0 x (pos t.a c.a blank)) (r : Prepared t.b 0 y (pos t.b c.b blank)) :
    let d := cursor t c blank x y
    Good t d ∧ d.report t = c.report t := by
  rcases c with ⟨mode,a,b⟩
  cases blank
  · have same : extra t (cursor t ⟨mode,a,b⟩ false x y) := by cases mode <;> exact h.aux
    exact ⟨⟨⟨l,h.ca.2⟩,⟨r,h.cb.2⟩,h.left,h.right,same⟩,rfl⟩
  · have eq : mode = .done := cond rfl
    subst mode
    exact ⟨Good.done ⟨l,h.ca.2⟩ ⟨r,h.cb.2⟩,rfl⟩

def args (t : Trees) (s : State) (out : Option State) := Algebra.args t s (out.map (State.value t))

structure Result (t : Trees) (s : State) (blank : Bool) (pol : RunPolicy) (m : Memory) (out : Option State) (mem : Memory) : Prop where
  receipt : Range.Staged pol m (need t.a s.a blank) (need t.b s.b blank) (out.map Create.paths) mem
  ready : ∀ d, out = some d → d = cursor t s blank d.a.tape d.b.tape ∧ Good t d ∧ d.report t = s.report t

def post (t : Trees) (s : State) (blank : Bool) (pol : RunPolicy) (m : Memory) : Post :=
  fun ok vals mem => ∃ out, ok = out.isSome ∧ vals = args t s out ∧ Result t s blank pol m out mem

def init (t : Trees) (s : State) := ((Bank.empty.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).set 2 (some (s.value t))
def bank (t : Trees) (s : State) (u : Bank) :=
  let b := (((u.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).set 2 none).set 3 none
  let a := (b.set 4 (some (s.a.value t.a))).set 5 (some (s.b.value t.b))
  ((a.put 6 s.mode.word).set 7 (reg s.a.n)).set 8 (reg s.b.n)
def filled (t : Trees) (s d : State) (u : Bank) :=
  ((bank t s u).set 9 (some (d.a.value t.a))).set 10 (some (d.b.value t.b))

end Clone

end Algebra

end ViveProofs.Libraries.BTree
