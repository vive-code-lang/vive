-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Contents

/-! Inlining calls in a package body preserves the worker's name,
    origin and native leaf. Receipts and host grants use this identity. -/
namespace ViveProofs.Packages.BodyGrants
open Vive.Core Vive.Compiler.Package

structure Identity (a b : Proc) : Prop where
  name : b.name = a.name
  origin : b.origin = a.origin
  leaf : b.nativeLeaf = a.nativeLeaf

theorem atCalls (p : Optimizer.ImportBody.Sources) (q : CheckedProc) (external : CheckedProc → Bool)
    (table? : CheckedProc → Option WordTable := fun _ => none) :
    Identity q.decl (Optimizer.ImportBody.atCalls p q external table?).1.decl := by
  unfold Optimizer.ImportBody.atCalls
  dsimp only [Id.run,bind,pure]
  repeat' first | exact ⟨rfl,rfl,rfl⟩ | split

theorem localBody (l : Placement) (o : RecipeOptions) (root n : String) :
    Identity l.workers.byName[n]!.decl (Contents.localBody l o root n).decl := by
  unfold Contents.localBody Contents.included
  split
  · exact atCalls _ _ _ _
  · exact ⟨rfl,rfl,rfl⟩

end ViveProofs.Packages.BodyGrants
