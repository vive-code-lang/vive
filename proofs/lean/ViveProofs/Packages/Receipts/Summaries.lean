-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Receipts.Inputs

/-! Link options supply effect summaries to installed providers. After
    placement, only the provider symbols in the selected graph matter. -/
namespace ViveProofs.Packages.Receipts
open Vive.Core Vive.Compiler.Package

variable {separate : Std.HashSet String}

def Imported (l : Placement) (x y : Layout.Summaries) := ∀ n provider,
  (source l n).decl.nativeLeaf = some (.linked provider) → x[provider.symbol]? = y[provider.symbol]?

variable {l : Placement} {x y : Layout.Summaries} {opt : Bool} {dirs : Option (List (String × String))}

namespace Imported
variable (h : Imported l x y)
include h

private theorem effect (n : String) (count : Nat) (body : Body) (same : body.decl.nativeLeaf = (source l n).decl.nativeLeaf) :
    supplied ⟨x,opt,dirs,separate⟩ body count = supplied ⟨y,opt,dirs,separate⟩ body count := by
  unfold supplied
  rw [same]
  split
  · rename_i v hit
    rw [h n v hit]
  · rfl

theorem part (root : String) : WorkerRecipe.part l ⟨x,opt,dirs,separate⟩ root = WorkerRecipe.part l ⟨y,opt,dirs,separate⟩ root := by
  funext n
  rw [shape,shape]
  have choices : WorkerRecipe.copies l ⟨x,opt,dirs,separate⟩ root = WorkerRecipe.copies l ⟨y,opt,dirs,separate⟩ root := rfl
  rw [choices]
  simp only [RecipeOptions.external]
  split
  · rfl
  · let b := Body.pack (Contents.localBody l ⟨x,opt,dirs,separate⟩ root n)
    have leaf : b.decl.nativeLeaf = (source l n).decl.nativeLeaf := (BodyGrants.localBody l ⟨x,opt,dirs,separate⟩ root n).leaf
    unfold localRow
    dsimp only
    rw [h.effect n _ b leaf]
    rfl

theorem worker : buildWorker l ⟨x,opt,dirs,separate⟩ = buildWorker l ⟨y,opt,dirs,separate⟩ := by
  funext n
  have item := h.part (separate := separate) (opt := opt) (dirs := dirs) n
  unfold WorkerRecipe.part WorkerRecipe.copies at item
  unfold buildWorker workerFrom gatherParts
  dsimp only at item ⊢
  rw [item]
  rfl

theorem link : l.link es ⟨x,opt,dirs,separate⟩ = l.link es ⟨y,opt,dirs,separate⟩ := by
  have wrapper : buildWrapper l ⟨x,opt,dirs,separate⟩ = buildWrapper l ⟨y,opt,dirs,separate⟩ := rfl
  have host : buildHost l ⟨x,opt,dirs,separate⟩ = buildHost l ⟨y,opt,dirs,separate⟩ := by
    funext e
    unfold buildHost hostFrom
    rw [h.worker,wrapper]
  unfold Placement.link Placement.builders
  rw [h.worker,host]

end Imported
end ViveProofs.Packages.Receipts
