-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Model.Plan

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

namespace Planner

open Stable (Indices)
open KeySort (Rows)
open KeySort.Direction (Class)

def code (dir permutation : String) : List Instr :=
  [.step (.call dir [] [0, 2] []) 1 7,
   .step (.cmp .eq (.reg 2) (.lit 2)) 2 4,
   .step (.call permutation [] [0, 3] []) 3 7,
   .jump 5,
   .step (.alloc 3 (.lit 0)) 5 7,
   .step (.pack 1 [2, 3]) 6 6,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) where
  direction : Target p
  permutation : Target p
  body : Body q (code direction.name permutation.name) 2
  scan : KeySort.Direction.Layout p direction.proc projection
  plan : KeySort.Planning.Layout p permutation.proc projection

def inspect (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) : Option (Layout p q projection) := do
  let d ← target p q 0
  let k ← target p q 2
  return ⟨d,k,(← body? q (code d.name k.name) 2).down,← KeySort.Direction.inspect p d.proc projection,
    ← KeySort.Planning.inspect p k.proc projection⟩

def args (v : Rows) (value : Option Plan) := #[v.slot,value.map Plan.value]
def state (v : Rows) (c : Class) (a : Option Indices) := ((Bank.empty.set 0 v.slot).put 2 c.word).set 3 (a.bind Indices.slot)

def result (v : Rows) (pol : RunPolicy) (m : Memory) : Post := fun ok out after =>
  ∃ plan, ok = plan.isSome ∧ out = args v plan ∧ Plan.Calculation v pol m plan after

variable {p : Checked} {q : CheckedProc} {v : Rows} {pol : RunPolicy} {m : Memory} (g : Layout p q v.plan)

include g

private theorem pack {c : Class} {idx : Indices} (post : Plan.Calculation v pol m (some ⟨c,idx⟩) after) :
    At p pol q 4 5 after (state v c idx) (result v pol m) := by
  let plan : Plan := ⟨c,idx⟩
  let out := (Bank.empty.set 0 v.slot).set 1 (some plan.value)
  refine At.advance (g.body.site 5) (ok := true) (t := out) (after := after) rfl ?_
  exact At.finish (g.body.site 6) (args v (some plan)) rfl ⟨some plan,rfl,rfl,post⟩

private theorem choose (d : Class) (dir : KeySort.Direction.Matches v d) :
    At p pol q 4 1 m (state v d none) (result v pol m) := by
  refine At.eq (g.body.site 1) d.word rfl ?_ ?_
  · intro mix
    have h : d = .mixed := by cases d <;> simp_all [Class.word]
    subst d
    obtain ⟨_,out,mem,ran,plan⟩ := KeySort.Planning.worker (m := m) (pol := pol) (v := v) g.plan
    have post := Plan.Calculation.merge dir plan
    refine At.call g.permutation (g.body.site 2) (·.set 3 (out.bind Indices.slot)) ran rfl (by exact Nat.le_refl 2)
      (restore_set (by simp) rfl) ?_
    cases out with
    | none => exact At.finish (g.body.site 7) (args v none) rfl ⟨none,rfl,rfl,post⟩
    | some idx => exact At.jump (g.body.site 3) (pack (c := .mixed) (idx := idx) g post)
  · intro mono
    have post : Plan.Calculation v pol m (some (Plan.full m d)) (KeySort.Planning.identity m) := by
      cases d with
      | mixed => exact (mono rfl).elim
      | forward => exact .forward dir
      | reverse => exact .reverse dir
    refine KeySort.Planning.zero (g.body.site 4) rfl ?_
    exact pack (c := d) (idx := Stable.Scratch.fresh m 0) g post

theorem worker : ∃ cost plan after, Returns p pol cost (Machine.frame q (args v none)) m plan.isSome (args v plan) after ∧
    Plan.Calculation v pol m plan after := by
  have out : Produces p pol (Machine.frame q (args v none)) m (result v pol m) := by
    obtain ⟨_,d,run_,ans⟩ := KeySort.Direction.worker (m := m) (pol := pol) (v := v) g.scan
    refine Produces.start g.body (n := 4) (s := Bank.empty.set 0 v.slot) ?_ rfl
    refine At.call g.direction (g.body.site 0) (·.put 2 d.word) run_ rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
    exact choose g d ans
  obtain ⟨n,_,_,t,ran,plan,rfl,rfl,post⟩ := out
  exact ⟨n,plan,t,ran,post⟩

end Planner

end ViveProofs.Libraries.Resident.Cached
