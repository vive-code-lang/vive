-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Tables.Spelling
import ViveProofs.CoreSyntax.Physical.Tables.Width

/-! One scalar token contributes either its numeric value or the
    bytes of a full-width, most-significant-first literal. -/
namespace ViveProofs.CoreSyntax.Physical.Tables
open Vive.Core (WordWidth wordLiteral?)
open Vive.Core.ByteLiterals (decodePacked)
open Vive.Core.WordTable (byteEntry scalar)
open Codes.Lookup (word)

def Packed (wd : WordWidth) (token : String) (n : UInt64) :=
  ∃ bs, Big token bs ∧ bs.length = wd.bits / 8 ∧ n = word bs

theorem byteEntry_iff : byteEntry wd token = .ok n ↔ Packed wd token n := by
  constructor
  · intro read
    cases e : decodePacked token with
    | error _ => simp [byteEntry,e,bind,Except.bind] at read
    | ok bytes =>
      by_cases len : bytes.size = wd.bits / 8
      · simp [byteEntry,e,←len,pure,Except.pure,bind,Except.bind] at read
        refine ⟨bytes.toList,packed_iff.mp e,len,?_⟩
        rw [← read,← Array.foldl_toList]; rfl
      · simp [byteEntry,e,len,bind,Except.bind] at read
  · rintro ⟨bs,src,len,rfl⟩
    have read : decodePacked token = .ok bs.toArray := packed_iff.mpr (by simpa)
    simp [byteEntry,read,←len,word,bind,Except.bind,pure,Except.pure]
    rfl

theorem Packed.fits (h : Packed wd text n) : Fits wd n := by
  obtain ⟨_,_,width,rfl⟩ := h
  exact big_fits width

theorem Packed.external (h : Packed wd text n) : wordLiteral? text = .ok none ∧ Vive.Core.ByteLiterals.quoted text = false :=
  let ⟨_,b,_⟩ := h
  b.external

def Scalar (wd : WordWidth) (s : String) (n : UInt64) := Numeral s n.toNat ∨ Packed wd s n

theorem scalar_iff : scalar wd token = .ok n ↔ Scalar wd token n := by
  constructor
  · intro h
    cases e : wordLiteral? token with
    | error _ => simp [scalar,e,bind,Except.bind] at h
    | ok value =>
      cases value with
      | none => exact .inr (byteEntry_iff.mp (by simpa [scalar,e,bind,Except.bind] using h))
      | some w =>
        simp [scalar,e,bind,Except.bind,pure,Except.pure] at h
        subst w
        exact .inl (word_iff.mp e)
  · rintro (dec | be)
    · simp [scalar,word_iff.mpr dec,bind,Except.bind,pure,Except.pure]
    · simp [scalar,be.external.1,byteEntry_iff.mpr be,bind,Except.bind]

theorem Scalar.unquoted (s : Scalar wd token n) : Vive.Core.ByteLiterals.quoted token = false :=
  s.elim (fun num => Tables.unquoted (word_iff.mpr num)) (·.external.2)

end ViveProofs.CoreSyntax.Physical.Tables
