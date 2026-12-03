-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.AddField
import ViveProofs.CoreSyntax.Physical.Series

/-! A list of byte fields is read in source order. Its successful
    fold produces all declared fields, each in bounds and disjoint
    from every other declaration. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteFields ByteField)
open Header (bind_iff)
open Types (Each)

abbrev Fields (size : UInt64) := Series Entry (Fits size) Separate

theorem fields_iff (words : List String) :
    words.foldlM (ByteFields.addField name size) [] = .ok out ↔ Fields size words out.reverse :=
  Series.read_iff (step := ByteFields.addField name size) (form := Entry) (valid := Fits size) (apart := Separate)
    (fun _ _ _ => added_iff) words

theorem Fields.unique (one : Fields n ws a) (two : Fields n ws b) : a = b := by
  have x := (fields_iff (name := "") (out := a.reverse) ws).mpr (by simpa using one)
  have y := (fields_iff (name := "") (out := b.reverse) ws).mpr (by simpa using two)
  simpa using x.symm.trans y

end ViveProofs.CoreSyntax.Physical.Bytes
