-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Generation.Rows
import ViveProofs.Effects.Spawn

namespace ViveProofs.Effects.Generation

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

def Selected (source : String × ParsedModule) (d : Decl) (w : Work) :=
  ∃ f, d.value = .function f ∧ f.typeParameters.isEmpty ∧ w = ⟨source.1,d,f,source.2.statementHeads⟩

def Authored (units : Array (String × ParsedModule)) (w : Work) :=
  ∃ source ∈ units, ∃ d ∈ source.2.declarations, Selected source d w

private theorem collect_iff (w : Work) (src) (d : Decl) (xs) :
    w ∈ Work.collect src xs d ↔ w ∈ xs ∨ Selected src d w := by
  cases eq : d.value <;> simp [Work.collect,Selected,eq]
  split <;> simp_all

theorem work_iff (units) (w : Work) : w ∈ workList units ↔ Authored units w := by
  have unit (xs : Array Work) (src : String × ParsedModule) :
      w ∈ src.2.declarations.foldl (Work.collect src) xs ↔
        w ∈ xs ∨ ∃ d ∈ src.2.declarations, Selected src d w := by
    rw [← Array.foldl_toList]
    simpa using accumulates (Work.collect src) (w ∈ ·) (Selected src · w)
      (fun a d => collect_iff w src d a) src.2.declarations.toList xs
  unfold workList Authored
  rw [← Array.foldl_toList]
  simpa using accumulates _ (w ∈ ·) _ unit units.toList #[]

theorem Authored.function (a : Authored units w) : w.decl.value = .function w.function := by
  obtain ⟨_,_,_,_,_,shape,_,rfl⟩ := a
  exact shape

end ViveProofs.Effects.Generation
