-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Archive
import ViveProofs.Packages.Codec.Link
import Vive.Compiler.Package.Link
import Vive.Compiler.Package.Native
import Vive.Compiler.Package.Recipes

namespace ViveProofs.Packages.Codec
open Lean (fromJson? toJson)
open Vive.Core
open scoped Vive.Compiler.Package.WordCodec

theorem procedure_fixed : Fixed procedure := by
  intro j x ok
  unpack_read ok
  unfold procedure
  congr 1
  apply Fixed.field text_fixed.array; assumption

theorem slice_fixed : Fixed slice := by
  intro j x ok
  unpack_read ok
  unfold slice
  congr 1
  apply Fixed.field procedure_fixed; assumption

theorem body_fixed : Fixed body := by
  intro j x ok
  unpack_read ok
  unfold body
  congr 1
  apply Fixed.field procedure_fixed; assumption

theorem member_fixed : Fixed member := by
  intro j x ok
  unpack_read ok
  unfold member
  congr 1
  · apply Fixed.field procedure_fixed; assumption
  · apply Fixed.field body_fixed.option; assumption

theorem image_fixed : Fixed image := by
  intro j x ok
  unpack_read ok
  unfold image
  congr 1
  · apply Fixed.field header_fixed.list; assumption
  · apply Fixed.field slice_fixed.list; assumption
  · apply Fixed.field member_fixed.list; assumption

theorem initializers_fixed : Fixed initializers := by
  intro j x ok
  unpack_read ok
  unfold initializers
  congr 1
  apply Fixed.field body_fixed.list; assumption

theorem recipe_fixed : Fixed recipe := by
  intro j x ok
  unpack_read ok
  unfold recipe
  congr 1
  · apply Fixed.field body_fixed.list; assumption
  · apply Fixed.field body_fixed.list; assumption
  · apply Fixed.field initializers_fixed.option; assumption

open Vive.Compiler.Package (Recipe LinkRequest render)

theorem read_packaged (ok : fromJson? input = .ok (u : Image)) : recover u = .ok u := by
  unfold recover
  rw [read_image u,image_fixed ok]

theorem read_native (ok : fromJson? input = .ok (r : Recipe)) : fromJson? (toJson r) = .ok r := by
  rw [read_recipe r,recipe_fixed ok]

def Serialized (us : List Image) := ∀ u ∈ us, ∃ j : Lean.Json, fromJson? j = .ok u

theorem reopen_eq (input : Serialized us) : reopen us = .ok us := by
  unfold reopen
  induction us with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨j,ok⟩ := input u (.head _)
    rw [List.mapM_cons,read_packaged ok,ih (fun x m => input x (.tail _ m))]
    rfl

theorem compile_same (r : LinkRequest) (input : Serialized us) : (reopen us >>= r.compile) = r.compile us := by
  rw [reopen_eq input]; rfl

theorem render_same (ok : fromJson? input = .ok (r : Recipe)) : (fromJson? (toJson r) >>= render) = render r := by
  rw [read_native ok]; rfl

end ViveProofs.Packages.Codec
