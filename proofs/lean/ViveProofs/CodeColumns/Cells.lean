-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns
import ViveProofs.Codes.Header
import ViveProofs.Grammar.ByteLiterals
import ViveProofs.Text.Hex

namespace ViveProofs.CodeColumns
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Core.Result (bind_ok)

/-- A numeric attribute is either a qualified code from the importing
    file's visible scope or a physical word literal. -/
def Value (codes : Codes) (raw : String) (n : Nat) : Prop :=
  match Codes.qualified? raw with
  | some (family,member) => Codes.lookup codes family member = some n
  | none => ∃ w, Vive.Core.wordLiteral? raw = .ok (some w) ∧ w.toNat = n

theorem number_iff (codes : Codes) (site : Vive.Source.Line) (raw : String) (w : Vive.Core.IR.WordWidth) :
    cell codes site ⟨name,some w⟩ raw = .ok text ↔
      ∃ n, Value codes raw n ∧ n < 2^w.bits ∧ text = toString n := by
  unfold cell Value
  dsimp only
  cases Codes.qualified? raw with
  | some pair =>
    rcases pair with ⟨family,member⟩
    cases v : Codes.lookup codes family member <;>
      simp only [Codes.lookup,Codes.group?] at v <;>
      simp [v,Codes.lookup,Codes.group?,bind,Except.bind,pure,Except.pure,eq_comm] <;> split <;> simp_all <;> omega
  | none =>
    cases read : Vive.Core.wordLiteral? raw with
    | error e => simp [read,Except.mapError,bind,Except.bind]
    | ok value => cases value <;> simp [read,Except.mapError,bind,Except.bind,pure,Except.pure,eq_comm] <;> split <;> simp_all <;> omega

theorem bytes_iff (codes : Codes) (site : Vive.Source.Line) (raw : String) :
    cell codes site ⟨name,none⟩ raw = .ok text ↔
      ∃ data, Grammar.ByteLiterals.Literal raw data ∧ text = Text.Hex.encode data := by
  unfold cell
  dsimp only
  cases read : Vive.Core.ByteLiterals.decode raw with
  | error e =>
    simp only [Except.mapError,bind,Except.bind]
    constructor
    · intro bad; contradiction
    · rintro ⟨data,h,_⟩
      have pass := (Grammar.ByteLiterals.decode_iff (bytes := data.toArray)).mpr h
      rw [read] at pass; contradiction
  | ok bytes =>
    simp only [Except.mapError,bind,Except.bind,pure,Except.pure,Text.Hex.encoded,Except.ok.injEq]
    constructor
    · intro eq
      exact ⟨_,Grammar.ByteLiterals.decode_iff.mp read,eq.symm⟩
    · rintro ⟨data,h,rfl⟩
      have pass := (Grammar.ByteLiterals.decode_iff (bytes := data.toArray)).mpr h
      cases Except.ok.inj (read.symm.trans pass)
      rfl

/-- Decoding an admitted header cell recovers every byte of its physical
    source literal, including zero and unpaired non-UTF-8 bytes. -/
theorem bytes_roundtrip (ok : cell codes site ⟨name,none⟩ raw = .ok text) :
    Text.Hex.decode text.toList = (Vive.Core.ByteLiterals.decode raw).toOption.map Array.toList := by
  obtain ⟨data,literal,rfl⟩ := (bytes_iff ..).mp ok
  rw [(Grammar.ByteLiterals.decode_iff (bytes := data.toArray)).mpr literal,Text.Hex.roundtrip]
  rfl

end ViveProofs.CodeColumns
