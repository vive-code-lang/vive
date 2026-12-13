-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns.Cells
import ViveProofs.Codes.Header
import ViveProofs.Grammar.ByteCells
import ViveProofs.Text.Hex.Literal
import ViveProofs.Text.Natural

namespace ViveProofs.CodeColumns
open Vive.Surface (decimalBits?)
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Core.Result (bind_ok)

/-- A numeric attribute is a visible ordinal, a checked family bit or
    empty mask, a word literal, or a nonnegative scalar member. -/
def Value (codes : Codes) (raw : String) (n : Nat) : Prop :=
  match CodeLabel.joined? raw with
  | some key =>
    if key.read == .mask then
      ∃ i, Codes.lookup codes key.family key.member = some i ∧ i < 64 ∧ n = 1 <<< i
    else Codes.lookup codes key.family key.member = some n
  | none => if raw.endsWith "::[]" then (codes.group? (raw.dropRight 4)).isSome ∧ n = 0
    else ViveProofs.Codes.NaturalConstant raw n

private theorem lookup_eq : Codes.lookup codes family member =
    (codes.group? family).bind (·.byName[member]?) := rfl

private theorem resolve_iff : resolveNumber codes raw = .ok n ↔ Value codes raw n := by
  unfold resolveNumber Value
  simp only [← ViveProofs.Codes.constant_iff]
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
    · cases read : integerConstant? raw with
      | error err => simp [empty,read,bind,Except.bind,pure,Except.pure]
      | ok value =>
        cases value with
        | none => simp [empty,read,bind,Except.bind,pure,Except.pure,throw]
        | some val => cases val <;> simp [empty,read,bind,Except.bind,pure,Except.pure,throw]; omega

theorem number_iff (codes : Codes) (site : Vive.Source.Line) (raw : String) (w : Vive.Core.IR.WordWidth) :
    cell codes site ⟨name,label,.unsigned w⟩ raw = .ok text ↔
      ∃ n, Value codes raw n ∧ n < 2^w.bits ∧ text = toString n := by
  simp only [← resolve_iff]
  unfold cell
  dsimp only
  cases read : resolveNumber codes raw with
  | error e => simp [read,Except.mapError,bind,Except.bind,pure,Except.pure]
  | ok value => simp [read,Except.mapError,bind,Except.bind,pure,Except.pure,eq_comm] <;> split <;> simp_all <;> omega

theorem bytes_iff (codes : Codes) (site : Vive.Source.Line) (raw : String) :
    cell codes site ⟨name,label,.bytes⟩ raw = .ok text ↔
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
    simp only [Except.mapError,bind,Except.bind,pure,Except.pure,Text.Hex.appended,String.empty_append,Except.ok.injEq]
    constructor
    · intro eq
      exact ⟨_,Grammar.ByteCells.decode_iff.mp read,eq.symm⟩
    · rintro ⟨data,h,rfl⟩
      have pass := (Grammar.ByteCells.decode_iff (bytes := data.toArray)).mpr h
      cases Except.ok.inj (read.symm.trans pass)
      rfl

/-- Decoding an admitted header cell recovers every byte of its physical
    source literal, including zero and unpaired non-UTF-8 bytes. -/
theorem bytes_roundtrip (ok : cell codes site ⟨name,label,.bytes⟩ raw = .ok text) :
    Text.Hex.decode text.toList = (Vive.Surface.Frame.CodeColumns.readBytes raw).toOption.map Array.toList := by
  obtain ⟨data,literal,rfl⟩ := (bytes_iff ..).mp ok
  rw [(Grammar.ByteCells.decode_iff (bytes := data.toArray)).mpr literal,Text.Hex.roundtrip]
  rfl

def escapeDigit (pair : String × Bool) (c : Char) :=
  ((if pair.2 then pair.1 ++ "\\x" else pair.1).push c,!pair.2)

theorem token_fold (hex : String) :
    byteToken hex = (hex.toList.foldl escapeDigit ("b\"",true)).1.push '"' := by
  change (hex.foldl escapeDigit ("b\"",true)).1.push '"' = _
  rw [String.foldl,(Text.Suffix.start hex).foldl (i:=0)]

private theorem escaped_digits (data : List UInt8) (acc : String) :
    (data.flatMap Text.Hex.digits).foldl escapeDigit (acc,true) =
      (String.mk (acc.toList ++ data.flatMap Text.Hex.escaped),true) := by
  induction data generalizing acc with
  | nil => simp
  | cons b tail ih =>
    have next : (Text.Hex.digits b).foldl escapeDigit (acc,true) =
        (String.mk (acc.toList ++ Text.Hex.escaped b),true) := by
      simp [Text.Hex.digits,Text.Hex.escaped,escapeDigit,String.push]
    rw [List.flatMap_cons,List.foldl_append,next,ih]
    simp [List.append_assoc]

/-- Reading the generated token yields the original bytes, even when
    they include zeros, quotes or invalid UTF-8 sequences. -/
theorem byte_token (data : List UInt8) :
    Vive.Core.ByteLiterals.decode (byteToken (Text.Hex.encode data)) = .ok data.toArray := by
  apply Grammar.ByteLiterals.decode_iff.mpr
  refine .binary ?_ (Text.Hex.literal_body data)
  rw [token_fold]
  change (((data.flatMap Text.Hex.digits).foldl escapeDigit ("b\"",true)).1.push '"').toList = _
  rw [escaped_digits]
  rfl

/-- Concatenation in a column splice preserves cell and byte order. -/
theorem joined_bytes (parts : List (List UInt8)) :
    Vive.Core.ByteLiterals.decode (byteToken (String.join (parts.map Text.Hex.encode))) = .ok parts.flatten.toArray := by
  rw [Text.Hex.joined,byte_token]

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

/-- The two decimal numerals meet the slash with no intervening space.
    The optional minus belongs to the ratio, including a zero numerator. -/
def Ratio (raw : String) (n d : Nat) : Prop :=
  ∃ a slash b eof, Vive.Surface.lexFrame "" (magnitude raw) 1 = .ok #[a,slash,b,eof] ∧
    a.isBase10 ∧ b.isBase10 ∧ slash.text = "/" ∧ a.text ++ "/" ++ b.text = magnitude raw ∧
    Text.Natural (a.text.replace "_" "") n ∧ Text.Natural (b.text.replace "_" "") d ∧ 0 < d

theorem ratio_iff : ratio? raw = some (n,d) ↔ Ratio raw n d := by
  unfold ratio? Ratio magnitude
  dsimp only
  generalize Vive.Surface.lexFrame "" (if raw.startsWith "-" then raw.drop 1 else raw) 1 = toks
  rcases toks with err | ⟨_ | ⟨a, _ | ⟨slash, _ | ⟨b, _ | ⟨eof, _ | ⟨last,rest⟩⟩⟩⟩⟩⟩
  all_goals try {change none = some (n,d) ↔ _; simp}
  change (do
    guard (a.isBase10 && b.isBase10 && slash.text == "/" && a.text ++ "/" ++ b.text == magnitude raw)
    let x ← (a.text.replace "_" "").toNat?
    let y ← (b.text.replace "_" "").toNat?
    guard (0 < y)
    return (x,y)) = some (n,d) ↔ _
  simp [guard,Option.bind_eq_some,Option.some.injEq,Text.toNat_iff,magnitude]
  constructor
  · rintro ⟨⟨ha,hb,hs,hm⟩,x,hx,y,hy,hd,rfl,rfl⟩
    exact ⟨a,slash,b,⟨rfl,rfl,rfl⟩,ha,hb,hs,hm,hx,hy,Nat.pos_of_ne_zero hd⟩
  · rintro ⟨_,_,_,⟨rfl,rfl,rfl⟩,ha,hb,hs,hm,hx,hy,hd⟩
    exact ⟨⟨ha,hb,hs,hm⟩,n,hx,d,hy,Nat.ne_of_gt hd,rfl,rfl⟩

theorem Ratio.not_decimal (r : Ratio raw n d) : ¬ Decimal raw := by
  obtain ⟨a,slash,b,e,eq,_⟩ := r
  rintro ⟨t,e',eq',_⟩
  rw [eq] at eq'
  have := congrArg Array.size (Except.ok.inj eq')
  simp at this

theorem Ratio.positive (r : Ratio raw n d) : 0 < d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hd⟩ := r
  exact hd

def Literal (raw : String) : Prop := Decimal raw ∨ ∃ n d, Ratio raw n d

def encoded (p : IEEE.Precision) (raw : String) : IEEE.Raw p :=
  match ratio? raw with
  | none => rounded p raw
  | some (n,d) => IEEE.pack p (raw.startsWith "-") n d 0

theorem Decimal.encoding (ok : Decimal raw) (p : IEEE.Precision) : encoded p raw = rounded p raw := by
  unfold encoded
  cases found : ratio? raw with
  | none => rfl
  | some pair => exact ((ratio_iff.mp found).not_decimal ok).elim

theorem Ratio.encoding (ok : Ratio raw n d) (p : IEEE.Precision) :
    encoded p raw = IEEE.pack p (raw.startsWith "-") n d 0 := by
  simp [encoded,ratio_iff.mpr ok]

theorem encoded_iff : floatingBits? p raw = some bits ↔ Literal raw ∧ bits = encoded p raw := by
  unfold floatingBits?
  cases e : decimalBits? p raw with
  | some dec =>
    obtain ⟨ok,rfl⟩ := decimal_iff.mp e
    simp [Literal,ok,ok.encoding p,eq_comm]
  | none =>
    have notDec : ¬Decimal raw := fun ok => by
      have found := (decimal_iff (p:=p)).mpr ⟨ok,rfl⟩
      rw [e] at found
      contradiction
    cases r : ratio? raw with
    | none => simp [r,Literal,notDec,← ratio_iff]
    | some pair =>
      rcases pair with ⟨n,d⟩
      have ok := ratio_iff.mp r
      have lit : Literal raw := .inr ⟨n,d,ok⟩
      simp [r,lit,ok.encoding p,eq_comm]

theorem floating_iff (codes : Codes) (col : String) :
    cell codes site ⟨col,label,.floating p⟩ raw = .ok text ↔
      Literal raw ∧ text = toString (encoded p raw).toNat := by
  unfold cell
  dsimp only
  cases read : floatingBits? p raw with
  | none =>
    constructor
    · intro bad; contradiction
    · rintro ⟨valid,_⟩
      have := (encoded_iff (p := p)).mpr ⟨valid,rfl⟩
      rw [read] at this
      contradiction
  | some v =>
    obtain ⟨valid,rfl⟩ := encoded_iff.mp read
    simp [valid,eq_comm,pure,Except.pure]

end ViveProofs.CodeColumns
