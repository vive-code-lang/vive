-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Worklist.Windows
import ViveProofs.Optimization.BitDemand.Worklist.Uses

namespace ViveProofs.Optimization.BitDemand.Worklist
open Vive.Core SSA
open SSA.WordFacts (Context Cache known wordFacts compare?)
open Vive.Core.BitDemand (Mask Demand propagate)

open SSA.WordFacts (contextOf)
open Vive.Core.BitDemand (Inputs Exits Observation OutputUse observe analyze)

def inputBits (p : CheckedProc) (d : Demand) (i : Nat) (a : Slot) :=
  if a.ty != .word && a.ty != .ref .word then all else if !a.live then 0 else
  if p.graph.valueAt? 0 i == some (.input i) then mask d (.input i) else all

def outputBits (d : Demand) (ok : Bool) : Binding → Mask
  | .value _ _ y n => (if ok then y else n).elim 0 (mask d)
  | .place _ => all

def output (d : Demand) (callee : String) (args : List Binding) : OutputUse :=
  ⟨callee,args.toArray.map (outputBits d true),args.toArray.map (outputBits d false)⟩

def proposal (ins : Inputs) (d : Demand) (site : Site) : Option OutputUse := match site.instruction with
  | .step (.call name [] args []) .. => if ins.contains name then some (output d name args) else none
  | _ => none

def report (c : Context) (ins : Inputs) (d : Demand) (s : Cache) (wide : Bool) : Observation :=
  { plan := if wide then (Vive.Core.BitDemand.projection c d s).1 else {}
    arguments := c.p.decl.args.toArray.mapIdx (inputBits c.p d)
    calls := (c.p.graph.sites.toList.filterMap (proposal ins d)).toArray }

abbrev answer (c : Context) (ins : Inputs) (exits : Exits) := Vive.Core.BitDemand.solve c ins exits {}
def proposed (c : Context) (ins : Inputs) (exits : Exits) :=
  let out := answer c ins exits
  (Vive.Core.BitDemand.projection c out.1 out.2).1

private theorem gather {g : α → Option β} {f : α → Array β → StateM σ (ForInStep (Array β))}
    (each : ∀ x a, f x a = pure (.yield ((g x).elim a a.push))) (xs : List α) (a : Array β) :
    forIn xs a f = pure (a.toList ++ xs.filterMap g).toArray := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons,each,pure_bind]
    simp only [ih,List.filterMap_cons]
    cases g x <;> simp

/-- Calls are reported in site order. A known direct call publishes
the demand for its own argument on each continuation independently. -/
theorem observe_eq (p : CheckedProc) (fs : Array (Option UInt64)) (ins : Inputs) (exits : Exits) (wide : Bool) :
    let c := contextOf p fs
    let out := answer c ins exits
    observe p fs ins exits wide = report c ins out.1 out.2 wide := by
  unfold observe
  dsimp only
  simp only [StateT.run',bind,StateT.bind]
  cases out : Vive.Core.BitDemand.solve (contextOf p fs) ins exits {} with
  | mk d s =>
    dsimp only
    rw [←Array.forIn_toList,gather (g := proposal ins d)]
    · cases wide <;> simp only [answer,out,report,pure,StateT.pure,StateT.bind,↓reduceIte,Bool.false_eq_true] <;> rfl
    · intro x a
      simp only [proposal]
      split <;> simp_all only
      all_goals repeat' first | rfl | split | simp_all

theorem observation (p fs ins exits wide) :
    (observe p fs ins exits wide).plan = if wide then proposed (contextOf p fs) ins exits else {} := by
  rw [observe_eq]; rfl

theorem analyze_eq (p fs) : analyze p fs =
    if Vive.Core.BitDemand.hasWide p then proposed (contextOf p fs) {} (fun _ _ => all) else {} := by
  unfold analyze
  dsimp only
  split <;> rfl

theorem projected (c : Context) (ins : Inputs) (exits : Exits) : Projected c (answer c ins exits).1 (proposed c ins exits) :=
  projection c _ _

end ViveProofs.Optimization.BitDemand.Worklist
