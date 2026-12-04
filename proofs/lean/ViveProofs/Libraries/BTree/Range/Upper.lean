-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Receipts
import ViveProofs.Libraries.BTree.Range.Join.Worker

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace Upper

open Resident.Stable.Scratch (retire)

def index (hit : Bool) := if hit then 5 else 3
def slots (hit : Bool) := if hit then [0,3,4,7,6,8] else [0,5,4,6]

def code (target join_ : String) (hit : Bool) : List Instr :=
  let i := index hit
  [.step (.set (i+2) (.lit 1)) 1 1,.step (.call target [] (slots hit) []) 2 4,
    .step (.call join_ [] [0,1,i+1,2,i+3,i] []) 3 5,.ret true,.step (.drop 1) 5 5,.ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) (bound : Bool) where
  target : Target p
  join_ : Target p
  body : Body q (code target.name join_.name bound) 3
  callee : Cursor.Open.Body_ p target.proc key bound
  merge : Join.Layout p join_.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) (bound : Bool) : Option (Layout p q key bound) := do
  let t ← target p q 1
  let j ← target p q 2
  return ⟨t,j,(← body? q (code t.name j.name bound) 3).down,
    ← Cursor.Open.read p t.proc key bound,← Join.inspect p j.proc key⟩

def args {v : Arena} (a : Bound v) (x : Interval) (front : Option Value) (range : Option Paths) :=
  match a with
  | none => #[ref v.object,front,reg (Join.left v x),result v x range]
  | some d => #[ref v.object,front,reg (Join.left v x),ref d.needle,word d.strict,result v x range]

def bank {v : Arena} (a : Bound v) (x : Interval) (t : Tape) :=
  let init := ((Bank.empty.set 0 (ref v.object)).set 1 (some t.value)).set 2 (reg (Join.left v x))
  match a with
  | none => init
  | some d => (init.set 3 (ref d.needle)).put 4 d.strict

def post {v : Arena} (a : Bound v) (x : Interval) (pol : RunPolicy) (m : Memory) (n : Nat) : Post :=
  fun ok vals mem => ∃ s, ok = s.isSome ∧ vals = args a x none s ∧ AcquiredBoth v x pol m n s mem

theorem worker {v : Arena} {a : Bound v} {x : Interval} (g : Layout p q v.projection a.isSome)
    (tree : Shape v z) (cut : a.cut true x.hi) (first_ : Acquired v 0 x.lo pol (needed v z) m (some t) mid) :
    ∃ cost out mem, Returns p pol cost (Machine.frame q (args a x (some t.value) none)) mid
      out.isSome (args a x none out) mem ∧ AcquiredBoth v x pol m (needed v z) out mem := by
  let i := index a.isSome
  let init := bank a x t
  obtain ⟨_,out,mem,ran,second⟩ := start (pol:=pol) (m:=mid) v a g.callee tree cut
  have proof : Produces p pol (Machine.frame q (args a x (some t.value) none)) mid (post a x pol m (needed v z)) := by
    refine Produces.start g.body (n:=i+4) (s:=init) ?_ (by cases a <;> rfl)
    refine At.write (g.body.site 0) (i+2) 1 (by cases a <;> rfl) ?_
    refine At.call g.target (g.body.site 1)
      (fun b => (b.set (i+1) (out.map Tape.value)).set (i+3) (stored v 1 x.hi out)) ran
      (by cases a <;> rfl) (by cases a <;> apply Nat.le_refl)
      (restore_pair (by cases a <;> simp [i,index,slots]) (by cases a <;> simp [i,index,slots]) (by cases a <;> rfl)) ?_
    cases out with
    | none =>
      refine drop (g.body.site 4) t (by cases a <;> rfl) ?_
      exact At.finish (g.body.site 5) (args a x none none) (by cases a <;> rfl) ⟨none,rfl,rfl,undo first_ second⟩
    | some w =>
      let s := Paths.mk t w
      obtain ⟨_,assembled⟩ := Join.worker (m:=mem) (pol:=pol) g.merge first_.next.bound second.next.bound s
      refine At.call g.join_ (g.body.site 2) (fun b => ((b.set 1 none).set (i+1) none).set i (some (image v x s)))
        assembled (by cases a <;> rfl) (by exact Nat.le_refl 6)
        (Resident.restore_three (by simp) (by simp [i]) (by simp [i]) (by cases a <;> rfl)) ?_
      exact At.finish (g.body.site 3) (args a x none (some s)) (by cases a <;> rfl) ⟨some s,rfl,rfl,done_ first_ second⟩
  obtain ⟨cost,_,_,_,run_,out,rfl,rfl,spec⟩ := proof
  exact ⟨cost,out,_,run_,spec⟩

end Upper

end Range

end ViveProofs.Libraries.BTree
