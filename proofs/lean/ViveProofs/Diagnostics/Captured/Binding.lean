-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Captured.Physical
import ViveProofs.CoreSyntax.File.Names.Original
import ViveProofs.Parser.Family.Loader.Cache
import ViveProofs.Diagnostics.Captured.Scope

/-! Lexical binding and frame preparation preserve the raw document and its physical rows. -/
namespace ViveProofs.Diagnostics.Captured
open Vive.Core

open Vive.Source
open Vive.Core.Result

theorem Named.reads (h : Named x y) (raw : Reads x key) : Reads y key :=
  ⟨h.2.2.2 _ raw.frame,by rw [h.2.2.1];exact raw.braces⟩

def native (docs : Texts) (key : String) := ∀ t, (key,t) ∈ docs → CoreSyntax.File.direct t

private theorem bound_reads (read : Reads start key) (run : Files.bindFrameImports start focus calls sym ty = .ok out) :
    Reads out key := by
  obtain ⟨_,install,_,_,frames,surface⟩ := bound_scope run
  have found := (named install).reads read
  exact ⟨by rw [frames]; exact found.frame,by rw [surface]; exact found.braces⟩

theorem binding_preserves {start : Files} {key : String} (direct : native start.texts key) (read : Reads start key)
    (cache : CoreSyntax.File.Original start.preparedFrames[key]?)
    (fmt : CoreSyntax.File.standalone text) (bind_ : Files.bindFrameImports start focus calls sym ty = .ok out) :
    Textual out key text := by
  refine ⟨bound_reads read bind_,fmt,.inr ?_⟩
  obtain ⟨_,install,keep|fresh⟩ := Parser.Family.Loader.bound bind_
  · rw [keep.2,(named install).2.1]
    exact cache
  cases hit : out.preparedFrames[key]? with
  | none => exact .none
  | some p =>
    obtain ⟨_,_,_,stored,_⟩ := fresh
    obtain ⟨⟨file,src⟩,mem,rfl,_,ready⟩ := Parser.Family.Scope.Last.hit ((stored key p).mp hit)
    rw [(named install).1] at mem
    exact .prepared (direct src mem) (Parser.Family.Loader.prepare_iff.mpr ready)

end ViveProofs.Diagnostics.Captured
