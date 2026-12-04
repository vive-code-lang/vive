-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Mixed.Sequence

/-! The production frame value-call pass preserves source order, adding its generated signatures once per spelling. -/
namespace ViveProofs.Inference.Origins.Mixed

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Surface.Rewrite (Paired)
open Vive.Source (valueCalls)

theorem projected (g : ModuleGraph) : Paired (Added g) g.modules (valueCalls g).1.modules := by
  simp only [valueCalls,Bind.bind,Pure.pure,Id.instMonad,Id.run]
  refine units (view := MProd.fst) ?_ ?_
  · rfl
  · intro unit prev
    dsimp only
    split <;> refine ⟨_,_,rfl,rfl,?_⟩
    all_goals
      refine calls (view := MProd.fst) ?_ ?_ _
      · rfl
      intro n before_
      dsimp only
      repeat' split
      all_goals first
        | exact ⟨_,rfl,.inl rfl⟩
        | refine ⟨_,rfl,.inr ⟨_,rfl,rfl,?_⟩⟩
          apply inserted (imports := (Resolve.Names.collect g).modules[unit.parsed.name.text]!.imports)
          all_goals first | assumption | rfl

end ViveProofs.Inference.Origins.Mixed
