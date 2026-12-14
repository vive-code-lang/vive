-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.State
import ViveProofs.Libraries.BTree.Algebra.Strategy.Worker
import ViveProofs.Libraries.BTree.Into.Projection.Size

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Create

open Resident.Stable.Scratch (retire)
open Relations.Merge (test)

def code (size plan init : String) : List Instr :=
  [.step (.call size [] [0, 4] []) 1 19,
   .step (.call size [] [1, 5] []) 2 19,
   .step (.call plan [] [0, 1, 4, 5, 2, 6] []) 3 19,
   .step (.cmp .lt (.reg 6) (.lit 5)) 6 4,
   .step (.cmp .eq (.reg 6) (.lit 6)) 6 5,
   .step (.cmp .le (.lit 10) (.reg 6)) 6 8,
   .step (.set 7 (.lit 1)) 7 7,
   .jump 9,
   .step (.set 7 (.lit 0)) 9 9,
   .step (.call init [] [0, 7, 8] []) 10 19,
   .step (.cmp .lt (.reg 6) (.lit 4)) 12 11,
   .step (.cmp .eq (.reg 6) (.lit 5)) 12 14,
   .step (.set 9 (.lit 1)) 13 13,
   .jump 15,
   .step (.set 9 (.lit 0)) 15 15,
   .step (.call init [] [1, 9, 10] []) 16 18,
   .step (.pack 3 [8, 10, 6, 4, 5]) 17 17,
   .ret true,
   .step (.drop 8) 19 19,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  size : Target p
  plan : Target p
  init : Target p
  body : Body q (code size.name plan.name init.name) 7
  sizeJob : Into.Projection.Count.Layout p size.proc
  planJob : Strategy.Layout p plan.proc key
  initJob : Side.Open.Layout p init.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let size ← target p q 0
  let plan ← target p q 2
  let init ← target p q 9
  let body ← body? q (code size.name plan.name init.name) 7
  return ⟨size,plan,init,body.down,
    ← Into.Projection.Count.inspect p size.proc,
    ← Strategy.inspect p plan.proc key,
    ← Side.Open.inspect p init.proc key⟩

def args (t : Trees) (k : Kind) (out : Option State) := #[Shared.loan t.a,Shared.loan t.b,word k.number,out.map (State.value t)]
def base (t : Trees) (k : Kind) := ((Bank.empty.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).put 2 k.number
def mode (t : Trees) (k : Kind) (plan : Mode) := (((base t k).set 4 (reg t.a.n)).set 5 (reg t.b.n)).put 6 plan.word
def bank (t : Trees) (k : Kind) (p : Mode) := (mode t k p).put 7 (number p.leftOn)

def paths (c : State) := Range.Paths.mk c.a.tape c.b.tape
abbrev leftWidth (t : Trees) (plan : Mode) := Side.Open.width t.a plan.leftOn t.depthA
abbrev rightWidth (t : Trees) (plan : Mode) := Side.Open.width t.b plan.rightOn t.depthB

structure Receipt (t : Trees) (plan : Mode) (pol : RunPolicy) (m : Memory) (out : Option State) (mem : Memory) : Prop where
  paid : Range.Staged pol m (leftWidth t plan) (rightWidth t plan) (out.map paths) mem
  initialized : ∀ s, out = some s → s = initial t plan s.a.tape s.b.tape ∧ Good t s

def result (t : Trees) (k : Kind) (pol : RunPolicy) (m : Memory) (out : Option State) (mem : Memory) :=
  ∃ plan, Plan t k plan ∧ Receipt t plan pol m out mem

theorem denotes (h : result t k pol m (some s) mem) : Good t s ∧ (s.report t).members = combines t k 0 0 := by
  obtain ⟨plan,valid,got⟩ := h
  obtain ⟨eq,ok⟩ := got.initialized s rfl
  refine ⟨ok,?_⟩
  rw [eq]; exact valid.denotes

def post (t : Trees) (k : Kind) (pol : RunPolicy) (m : Memory) : Post :=
  fun ok vals mem => ∃ out, ok = out.isSome ∧ vals = args t k out ∧ result t k pol m out mem

def piece (v : Arena) (on_ : Bool) := Side.value v (Side.Open.at_ v on_)

theorem undo (site : q.code[pc]? = some (.step (.drop i) y z))
    (v : Arena) (k : Nat) (a : Tape) (read : liveAt (packed n u) i = .ok (Side.value v k a))
    (next_ : At p pol q n y (retire a.path m) (Bank.set u i none) P) : At p pol q n pc m u P := by
  refine At.advance site (ok:=true) ?_ next_
  simp [runOp,read,Side.value,Shared.wrap,path,Cursor.image,Tape.value,release,retire,Resident.Stable.Indices.size,bind,pure,Except.bind,Except.pure,
    packed_set,-Array.set!_eq_setIfInBounds]

end Create

end Algebra

end ViveProofs.Libraries.BTree
