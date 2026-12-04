-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Intervals.Folding.Traversal
import ViveProofs.Effects.Generation.Folding

/-! For ordinary constant evaluation the numeric
    requirements remain empty. The folding predicate
    therefore describes success on every legal domain. -/
namespace ViveProofs.Inference.Bodies.Finalization
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)
open scoped ViveProofs.Effects.Generation

def OrdinaryConstants (c : Constants) := c.binder? = none ∧ c.needs = {}
def Preserves (c z : Constants) := OrdinaryConstants c → OrdinaryConstants z

instance : Std.Refl Preserves := ⟨fun _ => id⟩
instance : Trans Preserves Preserves Preserves := ⟨fun a b h => b (a h)⟩

abbrev Keeps (op : Constants.Fold α) := Relates Preserves op

@[local effect_steps] theorem finish_keeps (e v check) : Keeps (Constants.finish e v check) := by
  constructor
  intro q x z read m
  unfold Constants.finish at read
  obtain ⟨_,_,first,rest⟩ := (reads_bind ..).mp read
  cases first
  simp only [m.1,beq_iff_eq,reduceCtorEq,if_false] at rest
  repeat' first
    | (cases rest <;> exact m)
    | split at rest

@[local effect_steps] theorem literal_keeps (e n) : Keeps (Constants.literal e n) := by
  constructor
  intro q x z read m
  unfold Constants.literal at read
  obtain ⟨_,_,first,rest⟩ := (reads_bind ..).mp read
  cases first
  simp only [m.1,beq_iff_eq,reduceCtorEq,if_false,pure_bind] at rest
  repeat' first
    | exact (finish_keeps ..).success rest m
    | (cases rest <;> exact m)
    | split at rest

attribute [local effect_steps] Relates.lift Relates.pure Relates.get

private theorem keeps : (∀ e, Keeps (Constants.foldExpr e)) ∧ (∀ xs, Keeps (Constants.foldBlock xs)) := by
  apply Constants.foldExpr.mutual_induct
    (fun e => Keeps (Constants.foldExpr e))
    (fun xs => Keeps (Constants.foldBlock xs))
  all_goals intros
  all_goals first | unfold Constants.foldExpr | unfold Constants.foldBlock
  all_goals repeat' first | rfl | flow_step Relates.bind
  all_goals simp only [Keeps] at *
  all_goals solve_by_elim only [*]

theorem runs : constants c xs = .ok z ↔ Reads (Constants.foldBlock xs) c () z := by
  unfold constants
  cases stat : Pass.finish (Constants.foldBlock xs) c with
  | ok x =>
    obtain ⟨⟨⟩,a⟩ := x
    simp [←ViveProofs.Parser.finish_iff,stat,Functor.map,Except.map]
  | error msg => simp [←ViveProofs.Parser.finish_iff,stat,Functor.map,Except.map]

theorem computes (m : OrdinaryConstants c) (d : NumericDomain) (ok : NumericRequirements.Legal d) :
    (∃ z, constants c xs = .ok z) ↔ (Inference.Package.Intervals.Folding.body (Inference.Package.Intervals.Folding.view c) xs).accepts d := by
  have eq := Inference.Package.Intervals.Folding.compute_body (Inference.Package.Intervals.Folding.view c) xs
  constructor
  · rintro ⟨z,h⟩
    have read := runs.mp h
    obtain ⟨_,n⟩ := (keeps.2 xs).success read m
    have allowed : z.needs.accepts d := by rw [n]; exact NumericRequirements.empty_accepts ok
    exact ((eq.success read).domains _ ok).mp allowed |>.2
  · intro valid
    obtain ⟨⟨⟩,z,read,_⟩ := (eq.accepts ok).mpr ⟨by rw [m.2]; exact NumericRequirements.empty_accepts ok,valid⟩
    exact ⟨z,runs.mpr read⟩

end ViveProofs.Inference.Bodies.Finalization
