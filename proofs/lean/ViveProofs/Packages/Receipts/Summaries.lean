-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Receipts.Inputs

/-! Link options supply effect summaries to installed providers. After
    placement, only the provider symbols in the selected graph matter. -/
namespace ViveProofs.Packages.Receipts
open Vive.Core Vive.Compiler.Package

def Imported (l : Placement) (x y : Layout.Summaries) := ∀ n provider,
  (source l n).decl.nativeLeaf = some (.linked provider) → x[provider.symbol]? = y[provider.symbol]?

variable {l : Placement} {x y : Layout.Summaries} {opt : Bool} {dirs : Option (List (String × String))}

namespace Imported
variable (h : Imported l x y)
include h

private theorem effect (n : String) (count : Nat) (body : Body) (same : body.decl.nativeLeaf = (source l n).decl.nativeLeaf) :
    supplied ⟨x,opt,dirs⟩ body count = supplied ⟨y,opt,dirs⟩ body count := by
  unfold supplied
  rw [same]
  split
  · rename_i v hit
    rw [h n v hit]
  · rfl

theorem part (root : String) : WorkerRecipe.part l ⟨x,opt,dirs⟩ root = WorkerRecipe.part l ⟨y,opt,dirs⟩ root := by
  funext n
  rw [shape,shape]
  have choices : WorkerRecipe.copies l ⟨x,opt,dirs⟩ root = WorkerRecipe.copies l ⟨y,opt,dirs⟩ root := rfl
  rw [choices]
  split
  · rfl
  · let b := Body.pack (Contents.localBody l ⟨x,opt,dirs⟩ n)
    have leaf : b.decl.nativeLeaf = (source l n).decl.nativeLeaf := (BodyGrants.localBody l ⟨x,opt,dirs⟩ n).leaf
    unfold localRow
    dsimp only
    rw [h.effect n _ b leaf]
    rfl

theorem worker : buildWorker l ⟨x,opt,dirs⟩ = buildWorker l ⟨y,opt,dirs⟩ := by
  funext n
  have item := h.part (opt := opt) (dirs := dirs) n
  unfold WorkerRecipe.part WorkerRecipe.copies at item
  unfold buildWorker Placement.gather
  dsimp only at item ⊢
  rw [item]

theorem link : l.link es ⟨x,opt,dirs⟩ = l.link es ⟨y,opt,dirs⟩ := by
  have wrapper : buildWrapper l ⟨x,opt,dirs⟩ = buildWrapper l ⟨y,opt,dirs⟩ := rfl
  have host : buildHost l ⟨x,opt,dirs⟩ = buildHost l ⟨y,opt,dirs⟩ := by
    funext e
    unfold buildHost
    rw [h.worker,wrapper]
  unfold Placement.link
  rw [h.worker,host]

end Imported
end ViveProofs.Packages.Receipts
