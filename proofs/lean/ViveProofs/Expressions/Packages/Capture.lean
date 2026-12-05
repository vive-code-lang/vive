-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Packages.Input
import Vive.Editor.Project

/-! Extract the local documents and imported images from the already
    loaded package project, including any text supplied by an editor. -/
namespace ViveProofs.Expressions.Packages
open Vive.Core

def Text.capture (project : Vive.Editor.Project) (identity : String) : Result Text := do
  let some spec := project.packages.find? (·.request.identity == identity) | throw s!"missing package '{identity}'"
  let image := fun k => project.images.getD k (.error s!"missing image for '{k}'")
  let own ← image identity
  let deps ← spec.dependencies.mapM image
  let request := {spec.request with logicalImports := some (deps.flatMap (·.api)), templateImports := some (deps.flatMap (·.templates))}
  let mut files := {}
  for path in paths request do
    let some doc := own.docs[identity ++ "/" ++ path]? | throw s!"missing package document '{path}'"
    files := files.insert path doc.map.source
  return ofRequest request files (deps.map (Lean.toJson ∘ (·.unit)))

end ViveProofs.Expressions.Packages
