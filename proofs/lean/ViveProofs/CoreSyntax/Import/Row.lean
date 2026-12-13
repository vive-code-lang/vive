-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Import.Stream
import Vive.Core.Result

/-! An import or module header reads a whole token stream beginning
    at its authored row. Its extent leads to another indexed row. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Source (FileImport)
open Vive.Source.Rows (Row Extent)
open Vive.Surface (Parse Pass)
open Vive.Core.Result (bind_ok)
open Text (Suffix)

def Read (read : Parse α) (path text : String) (r : Row) (value : α) (skip : Extent) :=
  ∃ chars tokens stop rest, Suffix text r.slice.startPos.byteIdx chars ∧
    Scanned r.slice.startPos.byteIdx (.atPosition r.number 1) 0 chars #[] tokens stop ∧
    Pass.finish read {path,tokens} = .ok (value,rest) ∧ skip = r.after.extent stop

variable {read : Parse α} {value : α}

theorem read_iff (pos : File.Authored text r) :
    FileImport.parseRow read path r = .ok (value,skip) ↔ Read read path text r value skip := by
  unfold FileImport.parseRow Vive.Source.Rows.tokens
  rw [pos.source]
  constructor
  · intro ok
    obtain ⟨⟨tokens,stop⟩,scan,ok⟩ := bind_ok ok
    obtain ⟨⟨_,_⟩,parse,ok⟩ := bind_ok ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
    obtain ⟨_,start⟩ := pos.spelling
    exact ⟨_,_,_,_,start,scanned start scan,parse,rfl⟩
  · rintro ⟨_,_,_,_,start,scan,parse,rfl⟩
    rw [(rowTokens_iff start).mpr scan]
    simp only [bind,Except.bind,parse]
    rfl

theorem Read.resume (h : Read read path text r value skip)
    (pos : File.Authored text r) (src : File.CursorAt text r.after) :
    File.CursorAt text (r.after.advance skip) := by
  obtain ⟨_,_,_,_,suffix,scan,_,rfl⟩ := h
  exact scan.resume suffix pos src

end ViveProofs.CoreSyntax.Import
