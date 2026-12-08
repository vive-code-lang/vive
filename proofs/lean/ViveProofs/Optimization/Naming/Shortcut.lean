-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Index

/-! A cached predecessor crosses only singleton predecessors with no writes on either exit. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
abbrev Effects := Array SiteEffects

inductive Direct (preds : Preds) (effects : Effects) : Nat → Edge → Prop where
  | atEdge (only_ : preds[pc]! = [e]) : Direct preds effects pc e
  | skip (only_ : preds[pc]! = [.from prev exit])
      (success : effects[prev]!.success = []) (refusal : effects[prev]!.refusal = [])
      (before : Direct preds effects prev e) : Direct preds effects pc e

private def Links (preds : Preds) (effects : Effects) (s : Array Edge) :=
  ∀ pc < s.size, ∀ e, preds[pc]! = [e] → Direct preds effects pc s[pc]!

private theorem Direct.prior (links : Links preds effects s) (path : Direct preds effects pc e) :
    Direct preds effects pc (priorEdge preds effects s e) := by
  induction path with
  | skip one yes no _ ih => exact .skip one yes no ih
  | atEdge one =>
    rename_i pc' e'
    cases e' with
    | entry => exact .atEdge one
    | «from» prev side =>
      let usable := prev < s.size && effects[prev]!.success.isEmpty &&
        effects[prev]!.refusal.isEmpty && (preds[prev]! matches [_])
      change Direct preds effects pc' (if usable then s[prev]! else .from prev side)
      split
      · rename_i h
        simp only [usable,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at h
        obtain ⟨⟨⟨lt,yes⟩,no⟩,via⟩ := h
        split at via <;> try contradiction
        exact .skip one yes no (links _ lt _ (by assumption))
      · exact .atEdge one

private abbrev Queue := MProd (Array Edge) (List Nat)
private def append (preds : Preds) (effects : Effects) (q : Queue) (pc : Nat) : Queue :=
  let edge := match preds[pc]! with | [e] => priorEdge preds effects q.1 e | _ => .entry
  let later := match edge with
    | .from p _ => if p ≥ pc then pc :: q.2 else q.2
    | .entry => q.2
  ⟨q.1.push edge, later⟩

private abbrev revisit (preds : Preds) (effects : Effects) (s : Array Edge) (pc : Nat) :=
  s.set! pc (priorEdge preds effects s s[pc]!)

private theorem stream (step : Nat → Queue → Id (ForInStep Queue))
    (one : ∀ k a, step k a = .yield (append preds effects a k)) :
    forIn [:n] q step = (List.range n).foldl (append preds effects) q := by
  have same : step = fun k a => pure (.yield (append preds effects a k)) := funext fun k => funext (one k)
  rw [same,Std.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl]
  simp [List.range_eq_range',Std.Range.size]

private theorem shared_eq : sharedEdges n preds effects =
    let q := (List.range n).foldl (append preds effects) ⟨Array.emptyWithCapacity n,[]⟩
    q.2.foldl (revisit preds effects) q.1 := by
  simp only [sharedEdges,Id.run,Id.bind_eq,Id.pure_eq]
  rw [stream (preds := preds) (effects := effects)]
  intro pc q
  rfl

private theorem append_links (links : Links preds effects q.1) (size : q.1.size = pc) :
    Links preds effects (append preds effects q pc).1 := by
  intro i hi via one
  simp only [append,Array.size_push] at hi
  by_cases hit : i = pc
  · subst i
    simp only [append,one]
    rw [← size, getElem!_pos,Array.getElem_push_eq]
    exact Direct.prior links (.atEdge (size ▸ one))
  · have lt : i < q.fst.size := by omega
    simpa [append,getElem!_def,Array.getElem?_push,lt,Nat.ne_of_lt lt] using links i lt via one

private theorem built (preds : Preds) (effects : Effects) (n cap : Nat) :
    let q := (List.range n).foldl (append preds effects) ⟨Array.emptyWithCapacity cap,[]⟩
    q.1.size = n ∧ Links preds effects q.1 := by
  induction n with
  | zero => simp [Links]
  | succ n ih =>
    obtain ⟨length,links⟩ := ih
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ⟨by simp only [append,Array.size_push,length],append_links links length⟩

private theorem revisit_links (links : Links preds effects s) (pc : Nat) :
    Links preds effects (revisit preds effects s pc) := by
  intro i hi e one
  have inside : i < s.size := by simpa [revisit] using hi
  have path := links i inside e one
  by_cases hit : pc = i
  · subst pc
    simpa [revisit,getElem!_def,Array.getElem?_setIfInBounds,inside] using path.prior links
  · simpa [revisit,getElem!_def,Array.getElem?_setIfInBounds,hit] using path

theorem direct (entry : Array Bool) (code : Array Vive.Core.Instr) (effects preds) (bound : pc < code.size)
    (one : preds[pc]! = [e]) :
    Direct preds effects pc (CFG.index entry code effects preds).sharedIncoming[pc]! := by
  change Direct preds effects pc (sharedEdges code.size preds effects)[pc]!
  rw [shared_eq]
  let q := (List.range code.size).foldl (append preds effects) ⟨Array.emptyWithCapacity code.size,[]⟩
  let good := fun s : Array Edge => s.size = code.size ∧ Links preds effects s
  have facts : good (q.2.foldl (revisit preds effects) q.1) :=
    List.foldlRecOn (motive := good) _ _ (built preds effects code.size code.size) (fun _ h k _ =>
      ⟨by simpa [revisit] using h.1,revisit_links h.2 k⟩)
  exact facts.2 pc (facts.1.symm ▸ bound) e one

end ViveProofs.Optimization.Naming
