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

def roots (p : CheckedProc) (inputs : Inputs) (op : Operation Binding Word) : List Request := match op with
  | .scalar (.value ..) (.project _ ⟨true,[]⟩) => []
  | .borrow _ src ⟨false,[]⟩ => if p.decl.slots.toArray[src.home]!.ty == .word then [] else observed op
  | .drop b => if p.decl.slots.toArray[b.home]!.ty == .ref .word then [] else observed op
  | .set (.value ..) _ | .bin _ (.value ..) .. | .select _ (.value ..) .. => []
  | .byteLoad (.value ..) _ idx _ | .octetLoad (.value ..) _ idx _ => value idx all
  | .call name [] args [] => match inputs[name]? with
    | some needs => arguments needs args
    | none => observed op
  | _ => observed op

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
    cases role <;> cases b <;> first | rfl | (rename_i i v y n; cases v <;> rfl)
  · rintro w _ ys rfl
    rw [perform_append]
    cases w <;> rfl

private theorem gather {items : List α} {rs : α → List Request} {f : α → Demand → Id (ForInStep Demand)}
    (law : ∀ x d, f x d = .yield (perform d (rs x))) :
    forIn items d f = perform d (items.flatMap rs) := by
  induction items generalizing d with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,law,List.flatMap_cons,perform_append]
    exact ih

private theorem caller {needs : Array Mask} {args : List Binding} {f : Binding × Nat → Demand → Id (ForInStep Demand)}
    (h : ∀ b i d, f (b,i) d = .yield (perform d (binding b needs[i]!))) :
    forIn args.zipIdx d f = perform d (arguments needs args) :=
  gather (fun (b,i) d => h b i d)

private theorem results {items : List α} {rs : α → Request} {f : α → Demand → Id (ForInStep Demand)}
    (law : ∀ x d, f x d = .yield (d.add (rs x).1 (rs x).2)) :
    forIn items d f = perform d (items.map rs) := by
  induction items generalizing d with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,law,List.map_cons,perform_cons]
    exact ih

/-- Every observation is attributed to a particular return slot,
opaque use, byte index, or formal of a direct call. -/
theorem seed_eq (p : CheckedProc) (inputs : Inputs) (exits : Exits) :
    seed p inputs exits = perform {} (seeds p inputs exits) := by
  unfold seed seeds
  dsimp only
  rw [←Array.forIn_toList]
  apply gather
  intro site d
  cases hit : site.instruction with
  | ret ok =>
    simp only [initial,hit]
    rw [results (rs := fun r => (r.value,exits ok r.home))]
    · rfl
    · intros; rfl
  | step op i j =>
    simp only [initial,hit]
    fun_cases roots p inputs op <;> simp_all only [roots,observed_eq,pure_bind,bne_iff_ne,beq_iff_eq]
    all_goals try solve | rfl | rw [perform_value]; rfl | simp_all
    rename_i name args needs _
    rw [caller (needs := needs)]
    · rfl
    · intro b k state
      cases b with
      | value _ x => cases x <;> rfl
      | place => rfl
  | _ => simp [initial,hit]

end ViveProofs.Optimization.BitDemand.Worklist
