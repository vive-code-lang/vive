-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tables.Source
import ViveProofs.CoreSyntax.Physical.Tables.Offsets.Payload

/-! Decode the source image from the retained table declaration.
    The reference/C lookup correspondence uses this image. -/
namespace ViveProofs.CoreSyntax.Physical.Tables
open Vive.Core (WordWidth WordTable Result)
open Vive.Source (Line Declaration)
open Vive.Core.TableSpec (maxCount)
open Vive.Compiler.Correspondence.Tables (image)
open Types (Each each_iff)
open Header (bind_iff)

def Encoded (w : WordWidth) (ln : Line) (ns : List UInt64) :=
  Offsets.Values w ln ns ∧ ns.length ≤ maxCount

def Image (d : Declaration) (w : WordWidth) (rows : List (List UInt64)) :=
  ∃ n s, d.words = ["table",n,s] ∧ Spells s w ∧ Each (Encoded w) d.body.toList rows

private def entry (name : String) (w : WordWidth) (ln : Line) : Result (List UInt64) := do
  let ws ← WordTable.decodeRow name w {location := ln.location,content := ln.content}
  return ws.toList

private theorem item : entry n w ln = .ok ns ↔ Encoded w ln ns := by
  unfold entry
  simp only [bind_iff,pure,Except.pure,Except.ok.injEq,decode_iff]
  exact ⟨fun ⟨_,props,e⟩ => e ▸ props,fun ok => ⟨ns.toArray,ok,rfl⟩⟩

private theorem entries {ln : List Line} : ln.mapM (entry n w) = .ok ns ↔ Each (Encoded w) ln ns := by
  rw [each_iff]
  exact ⟨fun h => h.imp (fun _ _ _ read => item.mp read),fun h => h.imp (fun _ _ _ read => item.mpr read)⟩

theorem parse_iff : Vive.Compiler.Correspondence.Iteration.Row.parse d = .ok (w,xs) ↔ Image d w xs := by
  unfold Vive.Compiler.Correspondence.Iteration.Row.parse
  constructor
  · intro h
    split at h
    · rename_i n label eq
      obtain ⟨wd,width,more⟩ := bind_iff.mp h
      obtain ⟨groups,read,last⟩ := bind_iff.mp more
      cases last
      exact ⟨_,_,eq,width_iff.mp width,entries.mp read⟩
    · cases h
  · rintro ⟨n,s,e,label,decoded⟩
    rw [e]
    exact bind_iff.mpr ⟨w,width_iff.mpr label,bind_iff.mpr ⟨xs,entries.mpr decoded,rfl⟩⟩

theorem image_iff : image d = .ok t ↔ ∃ rows, Image d t.width rows ∧ t.words = rows.flatten.toArray := by
  unfold image
  constructor
  · intro h
    obtain ⟨⟨w,xs⟩,parse,last⟩ := bind_iff.mp h
    cases last
    exact ⟨xs,parse_iff.mp parse,rfl⟩
  · rintro ⟨xs,src,shape⟩
    refine bind_iff.mpr ⟨_,parse_iff.mpr src,?_⟩
    change (Except.ok (WordTable.mk t.width xs.flatten.toArray) : Result WordTable) = .ok t
    rw [← shape]

end ViveProofs.CoreSyntax.Physical.Tables
