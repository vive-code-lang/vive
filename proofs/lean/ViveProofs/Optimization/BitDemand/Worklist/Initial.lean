-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Worklist.Updates
import Vive.Core.IR.Traversal

namespace ViveProofs.Optimization.BitDemand.Worklist
open Vive.Core SSA
open SSA.WordFacts (Context Cache known wordFacts compare?)
open Vive.Core.BitDemand (Mask Demand propagate)

open Vive.Core.BitDemand (Inputs Exits seed)

def slot : IR.Role → Binding → List Request
  | .write,_ | .clear,_ => []
  | _,b => binding b all

def observed (op : Operation Binding Word) := op.foldOperands [] (fun s role b => s ++ slot role b) (fun s w => s ++ value w all)

def argument (needs : Array Mask) (item : Binding × Nat) := binding item.1 needs[item.2]!

def arguments (needs : Array Mask) (args : List Binding) := args.zipIdx.flatMap (argument needs)

def roots (p : CheckedProc) (inputs : Inputs) (op : Operation Binding Word) : List Request :=
  Vive.Core.BitDemand.roots p.decl.indexedSlots inputs op [] observed (fun w => value w all) arguments

def initial (p : CheckedProc) (inputs : Inputs) (exits : Exits) (site : SSA.Site) : List Request := match site.instruction with
  | .ret ok => site.returns.map (fun r => (r.value,exits ok r.home))
  | .step op .. => roots p inputs op
  | _ => []

def seeds (p : CheckedProc) (inputs : Inputs) (exits : Exits) := p.graph.sites.toList.flatMap (initial p inputs exits)

private theorem observed_eq (d : Demand) (op : Operation Binding Word) :
    d.observe op = perform d (observed op) := by
  unfold Demand.observe observed
  apply Operation.foldOperands_rel op (fun x ys => x = perform d ys)
  · rfl
  · rintro role b _ ys rfl
    rw [perform_append]
    cases role <;> simp [slot,perform_binding]
  · rintro w _ ys rfl
    rw [perform_append]
    exact (perform_value w).symm

private theorem gather {items : List α} {rs : α → List Request} {f : Demand → α → Demand}
    (law : ∀ d x, f d x = perform d (rs x)) :
    items.foldl f d = perform d (items.flatMap rs) := by
  induction items generalizing d with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,law,ih,List.flatMap_cons,perform_append]

/-- Every observation is attributed to a particular return slot,
opaque use, byte index, or formal of a direct call. -/
theorem seed_eq (p : CheckedProc) (inputs : Inputs) (exits : Exits) :
    seed p inputs exits = perform {} (seeds p inputs exits) := by
  unfold seed seeds
  dsimp only
  rw [←Array.foldl_toList]
  apply gather
  intro d site
  cases hit : site.instruction with
  | ret ok => simp only [initial,hit,perform,List.foldl_map]
  | step op i j =>
    simp only [initial,hit,roots]
    unfold Vive.Core.BitDemand.roots
    split <;> first | rfl | exact observed_eq _ _ | exact (perform_value _).symm | skip
    all_goals split <;> first | rfl | exact observed_eq _ _ | skip
    unfold arguments Vive.Analysis.Indexed.foldl
    apply gather
    rintro s ⟨b,k⟩
    exact (perform_binding b).symm
  | _ => simp [initial,hit]

end ViveProofs.Optimization.BitDemand.Worklist
