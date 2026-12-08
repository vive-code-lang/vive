-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns
import ViveProofs.Codes.Header
import ViveProofs.Grammar.ByteCells
import ViveProofs.Text.Hex

namespace ViveProofs.CodeColumns
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Core.Result (bind_ok)

/-- A numeric attribute is a visible ordinal, a checked bit selected
    from a visible family, its empty mask, or a physical word literal. -/
def Value (codes : Codes) (raw : String) (n : Nat) : Prop :=
  match CodeLabel.joined? raw with
  | some key =>
    if key.read == .mask then
      ∃ i, Codes.lookup codes key.family key.member = some i ∧ i < 64 ∧ n = 1 <<< i
    else Codes.lookup codes key.family key.member = some n
  | none => if raw.endsWith "::[]" then (codes.group? (raw.dropRight 4)).isSome ∧ n = 0
    else ∃ w, Vive.Core.wordLiteral? raw = .ok (some w) ∧ w.toNat = n

private theorem lookup_eq : Codes.lookup codes family member =
    (codes.group? family).bind (·.byName[member]?) := rfl

private theorem resolve_iff : resolveNumber codes raw = .ok n ↔ Value codes raw n := by
  unfold resolveNumber Value
  cases CodeLabel.joined? raw with
  | some key =>
    simp only [lookup_eq]
    cases h : codes.group? key.family with
    | none => simp [h,bind,Except.bind,pure,Except.pure,throw]
    | some group =>
      cases entry : group.byName[key.member]? with
      | none =>
        cases mask : (key.read == .mask) <;>
          simp [h,entry,mask,CodeGroup.value,bind,Except.bind,pure,Except.pure,throw]
      | some idx =>
        by_cases fits : idx < 64 <;> cases mask : (key.read == .mask) <;>
          simp [fits,h,entry,mask,CodeGroup.value,CodeGroup.bit,bind,Except.bind,pure,Except.pure,eq_comm]
  | none =>
    by_cases empty : raw.endsWith "::[]" = true
    · cases h : codes.group? (raw.dropRight 4) <;> simp [h,empty,bind,Except.bind,pure,Except.pure,eq_comm,throw]
    · cases read : Vive.Core.wordLiteral? raw with
      | error err => simp [empty,read,bind,Except.bind,pure,Except.pure]
      | ok value => cases value <;> simp [empty,read,bind,Except.bind,pure,Except.pure]

theorem number_iff (codes : Codes) (site : Vive.Source.Line) (raw : String) (w : Vive.Core.IR.WordWidth) :
    cell codes site ⟨name,.unsigned w⟩ raw = .ok text ↔
      ∃ n, Value codes raw n ∧ n < 2^w.bits ∧ text = toString n := by
  simp only [← resolve_iff]
  unfold cell
  dsimp only
  cases read : resolveNumber codes raw with
  | error e => simp [read,Except.mapError,bind,Except.bind,pure,Except.pure]
  | ok value => simp [read,Except.mapError,bind,Except.bind,pure,Except.pure,eq_comm] <;> split <;> simp_all <;> omega

theorem bytes_iff (codes : Codes) (site : Vive.Source.Line) (raw : String) :
    cell codes site ⟨name,.bytes⟩ raw = .ok text ↔
      ∃ data, Grammar.ByteCells.Literal raw data ∧ text = Text.Hex.encode data := by
  unfold cell
  dsimp only
  cases read : Vive.Surface.Frame.CodeColumns.readBytes raw with
  | error e =>
    simp only [Except.mapError,bind,Except.bind]
    constructor
    · intro bad; contradiction
    · rintro ⟨data,h,_⟩
      have pass := (Grammar.ByteCells.decode_iff (bytes := data.toArray)).mpr h
      rw [read] at pass; contradiction
  | ok bytes =>
    simp only [Except.mapError,bind,Except.bind,pure,Except.pure,Text.Hex.encoded,Except.ok.injEq]
    constructor
    · intro eq
      exact ⟨_,Grammar.ByteCells.decode_iff.mp read,eq.symm⟩
    · rintro ⟨data,h,rfl⟩
      have pass := (Grammar.ByteCells.decode_iff (bytes := data.toArray)).mpr h
      cases Except.ok.inj (read.symm.trans pass)
      rfl

/-- Decoding an admitted header cell recovers every byte of its physical
    source literal, including zero and unpaired non-UTF-8 bytes. -/
theorem bytes_roundtrip (ok : cell codes site ⟨name,.bytes⟩ raw = .ok text) :
    Text.Hex.decode text.toList = (Vive.Surface.Frame.CodeColumns.readBytes raw).toOption.map Array.toList := by
  obtain ⟨data,literal,rfl⟩ := (bytes_iff ..).mp ok
  rw [(Grammar.ByteCells.decode_iff (bytes := data.toArray)).mpr literal,Text.Hex.roundtrip]
  rfl

open Vive

def magnitude (raw : String) := if raw.startsWith "-" then raw.drop 1 else raw

def rounded (p : IEEE.Precision) (raw : String) : IEEE.Raw p :=
  let n := IEEE.ofDecimal p (magnitude raw)
  if raw.startsWith "-" then IEEE.negate p n else n

def Decimal (raw : String) : Prop :=
  ∃ t eof, Vive.Surface.lexFrame "" (magnitude raw) 1 = .ok #[t,eof] ∧ t.text = magnitude raw ∧ t.isBase10

theorem decimal_iff : decimalBits? p raw = some bits ↔ Decimal raw ∧ bits = rounded p raw := by
  unfold decimalBits? Decimal rounded magnitude
  dsimp only
  generalize Vive.Surface.lexFrame "" (if raw.startsWith "-" then raw.drop 1 else raw) 1 = tagged
  rcases tagged with err | ⟨_ | ⟨t, _ | ⟨eof, _ | ⟨last,rest⟩⟩⟩⟩
  · change none = some bits ↔ _
    simp
  · change none = some bits ↔ _
    simp
  · change none = some bits ↔ _
    simp
  · change (do
        guard (t.text == magnitude raw && t.isBase10)
        return rounded p raw) = some bits ↔ _
    cases valid : t.text == magnitude raw && t.isBase10 <;> simp [guard,valid,magnitude,rounded] at *
    · constructor
      · intro bad; contradiction
      · rintro ⟨⟨eq,dec⟩,_⟩; rw [valid eq] at dec; contradiction
    · exact ⟨fun h => ⟨valid,h.symm⟩,fun h => h.2.symm⟩
  · change none = some bits ↔ _
    simp

theorem floating_iff (codes : Codes) (col : String) :
    cell codes site ⟨col,.floating p⟩ raw = .ok text ↔
      Decimal raw ∧ text = toString (rounded p raw).toNat := by
  unfold cell
  dsimp only
  cases read : decimalBits? p raw with
  | none =>
    constructor
    · intro bad; contradiction
    · rintro ⟨valid,_⟩
      have := (decimal_iff (p := p)).mpr ⟨valid,rfl⟩
      rw [read] at this
      contradiction
  | some v =>
    obtain ⟨valid,rfl⟩ := decimal_iff.mp read
    simp [valid,eq_comm,pure,Except.pure]

end ViveProofs.CodeColumns
