-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Upper

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace One

def frontSlots (b : Bool) := if b then [0,6,4,5] else [0,1,2,6,4,5]
def backSlots (b : Bool) := if b then [0,4,5,1,2,3] else [0,4,5,3]
def code (a z : String) (b : Bool) : List Instr :=
  [.step (.set 6 (.lit 0)) 1 1,.step (.call a [] (frontSlots b) []) 2 4,
   .step (.call z [] (backSlots b) []) 3 4,.ret true,.ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) (b : Bool) where
  target : Target p
  end_ : Target p
  body : Body q (code target.name end_.name b) 3
  lower : Cursor.Open.Body_ p target.proc key (!b)
  upper : Upper.Layout p end_.proc key b

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) (b : Bool) : Option (Layout p q key b) := do
  let t ← target p q 1
  let j ← target p q 2
  return ⟨t,j,(← body? q (code t.name j.name b) 3).down,
    ← Cursor.Open.read p t.proc key (!b),← Upper.inspect p j.proc key b⟩

def low (a : Mark v) (b : Bool) := if b then none else some a
def high (a : Mark v) (b : Bool) := if b then some a else none
def args (a : Mark v) (x : Interval) (s : Option Paths) := #[ref v.object,ref a.needle,word a.strict,result v x s]
def bank (a : Mark v) := ((Bank.empty.set 0 (ref v.object)).set 1 (ref a.needle)).put 2 a.strict
def post (a : Mark v) (x : Interval) (pol : RunPolicy) (m : Memory) (n : Nat) : Post :=
  fun ok vals mem => ∃ s, ok = s.isSome ∧ vals = args a x s ∧ AcquiredBoth v x pol m n s mem

theorem worker {v : Arena} (g : Layout p q v.projection b) (a : Mark v)
    (tree : Shape v z) (cuts : Window (low a b) (high a b) x) :
    ∃ fuel s mem, Returns p pol fuel (Machine.frame q (args a x none)) m s.isSome (args a x s) mem ∧
      AcquiredBoth v x pol m (needed v z) s mem := by
  let first_ : opening p g.target.proc v (low a b) := by cases b <;> exact g.lower
  let second : Upper.Layout p g.end_.proc v.projection (high a b).isSome := by cases b <;> exact g.upper
  obtain ⟨_,out,mem,ran,start_⟩ := start (pol:=pol) (m:=m) v _ first_ tree cuts.front
  have proof : Produces p pol (Machine.frame q (args a x none)) m (post a x pol m (needed v z)) := by
    refine Produces.start g.body (n:=7) (s:=bank a) ?_ rfl
    refine At.write (g.body.site 0) 6 0 rfl ?_
    refine At.call g.target (g.body.site 1) (fun u => (u.set 4 (out.map Tape.value)).set 5 (stored v 0 x.lo out)) ran
      (by cases b <;> rfl) (by cases b <;> apply Nat.le_refl)
      (restore_pair (by cases b <;> simp [frontSlots]) (by cases b <;> simp [frontSlots]) (by cases b <;> rfl)) ?_
    cases out with
    | none => exact At.finish (g.body.site 4) (args a x none) rfl ⟨none,rfl,rfl,miss start_⟩
    | some t =>
      obtain ⟨_,v_,_,ready,info⟩ := Upper.worker second tree cuts.back start_
      refine At.call g.end_ (g.body.site 2) (fun u => (u.set 4 none).set 3 (result v x v_)) ready
        (by cases b <;> rfl) (by cases b <;> apply Nat.le_refl)
        (restore_pair (by cases b <;> simp [backSlots]) (by cases b <;> simp [backSlots]) (by cases b <;> rfl)) ?_
      cases v_ with
      | none => exact At.finish (g.body.site 4) (args a x none) rfl ⟨none,rfl,rfl,info⟩
      | some u => exact At.finish (g.body.site 3) (args a x (some u)) rfl ⟨some u,rfl,rfl,info⟩
  obtain ⟨cost,_,_,_,run_,out,rfl,rfl,post⟩ := proof
  exact ⟨cost,out,_,run_,post⟩

end One

end Range

end ViveProofs.Libraries.BTree
