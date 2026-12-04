-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Text.Reader
import Vive.Compiler.Package.MemoFile
import ViveProofs.Cost.Cache.Archive

namespace ViveProofs.Packages.Codec.Memo
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (SavedFrame Previous InputKey)
open Vive.Compiler.Package.MemoFile (Entry Header Contents)
open scoped Vive.Compiler.Package.WordCodec

record_codec SavedFrame

abbrev stored := Cost.Cache.onDisk

def slot (p : Entry) := (p.1, p.2.toSavedFrame, p.2.key.encode)

def packed (xs : List Entry) := xs.map slot

theorem packet_inj (eq : toJson (packed xs) = toJson (packed ys)) : packed xs = packed ys := by
  have q := congrArg (fromJson? (α := List (String × SavedFrame × String))) eq
  rw [Roundtrip.restored,Roundtrip.restored] at q
  exact Except.ok.inj q

def materialize (x : String × SavedFrame × String) : Entry := (x.1,⟨x.2.1,.stored x.2.2⟩)

theorem packet_eq (xs : List Entry) : (packed xs).map materialize = xs.map stored := by
  rw [packed,List.map_map];rfl

end ViveProofs.Packages.Codec.Memo
