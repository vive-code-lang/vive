-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Create.Code
import ViveProofs.Libraries.BTree.Algebra.Side.Clone

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Clone

def code (empty_ copy : String) : List Instr :=
  [.step (.unpack 2 [4, 6, 8, 9, 10]) 1 1,
   .step (.cmp .eq (.reg 8) (.lit 7)) 2 6,
   .step (.set 11 (.lit 0)) 3 3,
   .step (.call empty_ [] [0, 11, 5] []) 4 15,
   .step (.call empty_ [] [1, 11, 7] []) 5 14,
   .jump 8,
   .step (.call copy [] [0, 4, 5] []) 7 15,
   .step (.call copy [] [1, 6, 7] []) 8 14,
   .step (.set 12 (.reg 8)) 9 9,
   .step (.set 13 (.reg 9)) 10 10,
   .step (.set 14 (.reg 10)) 11 11,
   .step (.pack 3 [5, 7, 12, 13, 14]) 12 12,
   .step (.pack 2 [4, 6, 8, 9, 10]) 13 13,
   .ret true,
   .step (.drop 5) 15 15,
   .step (.pack 2 [4, 6, 8, 9, 10]) 16 16,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  empty_ : Target p
  copy : Target p
  body : Body q (code empty_.name copy.name) 11
  empty_Job : Side.Open.Layout p empty_.proc key
  copyJob : Side.Clone.Layout p copy.proc

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let empty_ ← target p q 3
  let copy ← target p q 6
  let body ← body? q (code empty_.name copy.name) 11
  return ⟨empty_,copy,body.down,
    ← Side.Open.inspect p empty_.proc key,
    ← Side.Clone.inspect p copy.proc⟩

def empty_ (s : State) := decide (s.mode = .done)
def pos (v : Arena) (a : Arm) (blank : Bool) := if blank then v.n else a.i
def need (v : Arena) (a : Arm) (blank : Bool) := if blank then 0 else Cursor.Clone.demand v 0 a.i a.tape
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
  let a := (b.set 4 (some (s.a.value t.a))).set 6 (some (s.b.value t.b))
  ((a.put 8 s.mode.word).set 9 (reg s.a.n)).set 10 (reg s.b.n)
def input (t : Trees) (s : State) (k : Bool) := if k then (bank t s Bank.empty).put 11 0 else bank t s Bank.empty
def filled (t : Trees) (s d : State) (u : Bank) := ((bank t s u).set 5 (some (d.a.value t.a))).set 7 (some (d.b.value t.b))

def reader (g : Layout p q key) (blank : Bool) := if blank then g.empty_ else g.copy
def params (v : Arena) (a : Arm) (k : Bool) (out : Option Tape) :=
  #[Shared.loan v,if k then word 0 else some (a.value v),out.map (Side.value v (pos v a k))]

theorem side (g : Layout p q key) (v : Arena) (a : Arm) (k : Bool) (tree : Shape v z) (ok : a.Valid v) :
    ∃ n b mem, Returns p pol n (Machine.frame (reader g k).proc (params v a k none)) m b.isSome (params v a k b) mem ∧
      Acquired v 0 (pos v a k) pol (need v a k) m b mem := by
  cases k
  · exact Side.Clone.worker g.copyJob ok.1
  · exact Side.Open.worker g.empty_Job tree false


end Clone

end Algebra

end ViveProofs.Libraries.BTree
