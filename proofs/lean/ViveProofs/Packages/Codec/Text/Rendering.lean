-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Text.Command

namespace ViveProofs.Packages.Codec.Text
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (Recipe render renderRecipes renderRequest renderState NativeProduct NativeFiles)
namespace Files

def group : Schema (List Recipe) := ⟨List.map recipe,read_recipe.list,recipe_fixed.list,write_recipe.list⟩

private theorem single (hit : fromJson? j = .ok (r : Recipe)) : ∃ t v, j = Json.obj t ∧ j.getObjVal? "symbol" = .ok v := by
  conv at hit => lhs; unpack_reader
  obtain ⟨_,symbol,_⟩ := Result.bind_ok hit
  cases h : j.getObjVal? "symbol" with
  | ok v =>
    cases j <;> try contradiction
    exact ⟨_,v,rfl,rfl⟩
  | error _ =>
    simp [Json.getObjValAs?,Json.getObjValD,h] at symbol
    contradiction

private theorem many (hit : fromJson? j = .ok (rs : List Recipe)) : ∃ a, j = Json.arr a := by
  cases j <;> try contradiction
  exact ⟨_,rfl⟩

def rendered (text : String) := (Vive.JsonInput.parse text >>= renderRequest).map Prod.fst

theorem one (ok : (certify native r doc).isOk) : rendered doc = (render (recipe r)).map NativeProduct.files := by
  obtain ⟨j,read,typed⟩ := Result.bind_ok ((certify_iff ..).mp ok)
  obtain ⟨_,_,rfl,symbol⟩ := single typed
  unfold rendered
  rw [read]
  simp only [bind,Except.bind,renderRequest,symbol,renderRecipes,typed,native,Std.HashSet.contains_empty]
  cases render (recipe r) <;> rfl

theorem grouped (ok : (certify group rs doc).isOk) : rendered doc = renderState (rs.map recipe) := by
  obtain ⟨j,read,typed⟩ := Result.bind_ok ((certify_iff ..).mp ok)
  obtain ⟨_,rfl⟩ := many typed
  unfold rendered
  rw [read]
  simp only [bind,Except.bind,renderRequest,Json.getObjVal?,renderRecipes,typed,renderState,group]

end Files

end ViveProofs.Packages.Codec.Text
