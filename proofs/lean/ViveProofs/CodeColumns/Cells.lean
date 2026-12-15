-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns.Cells
import ViveProofs.Codes.Header
import ViveProofs.Grammar.ByteCells
import ViveProofs.CoreSyntax.Physical.Tables.Scalar
import ViveProofs.Text.Hex.Literal
import ViveProofs.Grammar.Lexer.Decoding
import ViveProofs.Text.Suffix

namespace ViveProofs.CodeColumns
open Vive.Surface (decimalBits?)
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Core.Result (bind_ok)

/-- A numeric attribute is a visible ordinal, a checked family bit or
    empty mask, a Surface integer, or a nonnegative scalar member. -/
def Value (codes : Codes) (raw : String) (n : Nat) : Prop :=
  match CodeLabel.joined? raw with
  | some key =>
    if key.read == .mask then
      ∃ i, Codes.lookup codes key.family key.member = some i ∧ i < 64 ∧ n = 1 <<< i
    else Codes.lookup codes key.family key.member = some n
  | none => if raw.endsWith "::[]" then (codes.group? (Vive.Source.labelPath (raw.dropRight 4))).isSome ∧ n = 0
    else ViveProofs.Codes.NaturalConstant raw n

private theorem lookup_eq : Codes.lookup codes family member =
    (codes.group? family).bind (·.byName[member]?) := rfl

open Grammar.Lexer in
private theorem numeric (read : Vive.Surface.number.value? raw = some n) :
    CodeLabel.joined? raw = none ∧ raw.endsWith "::[]" = false := by
  have valid := (numeral_iff raw).mpr ⟨n,(Grammar.Lexical.Integer.value_iff ..).mp read⟩
  have clean := valid.excludes ':' (by decide)
  have no : raw.contains ':' = false := Bool.eq_false_iff.mpr (fun h => clean ((Text.contains_iff ..).mp h))
  refine ⟨by unfold CodeLabel.joined? Codes.parts?; rw [no]; rfl,Bool.eq_false_iff.mpr ?_⟩
  rintro h
  obtain ⟨_,split⟩ := (Text.endsWith_iff ..).mp h
  exact clean (split ▸ List.mem_append_right _ (by decide))

private theorem resolve_iff : resolveNumber codes raw = .ok n ↔ Value codes raw n := by
  unfold resolveNumber Value
  simp only [← ViveProofs.Codes.constant_iff]
  cases lit : Vive.Surface.number.value? raw
  case some v =>
    have first := Grammar.Lexer.integer_first ((Grammar.Lexical.Integer.value_iff ..).mp lit)
    obtain ⟨no,empty⟩ := numeric lit
    simp [integerConstant?,lit,no,empty,first,pure,Except.pure] <;> omega
  have same : integerMember? raw = integerConstant? raw := by simp [integerConstant?,lit]
  simp only [same,ite_self,pure_bind]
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
    · cases h : codes.group? (Vive.Source.labelPath (raw.dropRight 4)) <;> simp [h,empty,bind,Except.bind,pure,Except.pure,eq_comm,throw]
    · cases read : integerConstant? raw with
      | none => simp [empty,read,throw]
      | some val => cases val <;> simp [empty,read,bind,Except.bind,pure,Except.pure,throw]; omega

open CoreSyntax.Physical.Tables (Packed byteEntry_iff)

/-- A packed literal supplies the whole column width, most significant
    octet first. Other cells keep the ordinary number and member rules. -/
def Unsigned (codes : Codes) (w : Vive.Core.IR.WordWidth) (raw : String) (n : Nat) :=
  if raw.startsWith "be\"" then ∃ v, Packed w raw v ∧ n = v.toNat else Value codes raw n

private theorem cell_ok (codes : Codes) (site : Vive.Source.Line) (col : Column) (raw text : String) :
    cell codes site col raw = .ok text ↔ cellValue codes col raw = .ok text := by
  unfold cell
  cases cellValue codes col raw <;> simp [Except.tryCatch,invalidCodeRow,Vive.Surface.failAt]

theorem number_iff (codes : Codes) (site : Vive.Source.Line) (raw : String) (w : Vive.Core.IR.WordWidth) :
    cell codes site ⟨name,label,.unsigned w⟩ raw = .ok text ↔
      ∃ n, Unsigned codes w raw n ∧ n < 2^w.bits ∧ text = toString n := by
  have prefix_ : Vive.Core.ByteLiterals.packed raw = raw.startsWith "be\"" :=
    Bool.eq_iff_iff.mpr ((CoreSyntax.Physical.Tables.prefix_iff raw).trans (Text.startsWith_iff raw "be\"").symm)
  rw [cell_ok]
  unfold cellValue Unsigned
  dsimp only
  rw [prefix_]
  by_cases pre : raw.startsWith "be\""
  · simp only [pre,↓reduceIte,←byteEntry_iff]
    cases read : Vive.Core.WordTable.byteEntry w raw with
    | error e => simp [read,bind,Except.bind,pure,Except.pure]
    | ok v =>
      have fits := (byteEntry_iff.mp read).fits
      change v.toNat < 2^w.bits at fits
      simp [read,bind,Except.bind,pure,Except.pure,fits,eq_comm]
  simp only [if_neg pre,←resolve_iff]
  cases read : resolveNumber codes raw with
  | error e => simp [read,bind,Except.bind,pure,Except.pure]
  | ok value =>
    by_cases fits : value < 2^w.bits <;>
      simp [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _),
        read,bind,Except.bind,pure,Except.pure,throw,fits]
    exact eq_comm

theorem bytes_iff (codes : Codes) (site : Vive.Source.Line) (raw : String) :
    cell codes site ⟨name,label,.bytes⟩ raw = .ok text ↔
      ∃ data, Grammar.ByteCells.Literal raw data ∧ text = Text.Hex.encode data := by
  rw [cell_ok]
  unfold cellValue
  dsimp only
  cases read : Vive.Surface.Frame.CodeColumns.readBytes raw with
  | error e =>
    simp only [bind,Except.bind]
    constructor
    · intro bad; contradiction
    · rintro ⟨data,h,_⟩
      have pass := (Grammar.ByteCells.decode_iff (bytes := data.toArray)).mpr h
      rw [read] at pass; contradiction
  | ok bytes =>
    simp only [bind,Except.bind,pure,Except.pure,Text.Hex.appended,String.empty_append,Except.ok.injEq]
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
  ∃ t eof, Vive.Surface.lex "" (magnitude raw) 1 = .ok #[t,eof] ∧ t.text = magnitude raw ∧ t.isBase10

private theorem minus (s : String) : (s.front == '-') = s.startsWith "-" := by
  apply Bool.eq_iff_iff.mpr
  rw [Text.front_iff s '-' (by decide),List.head?_eq_some_iff,Text.startsWith_iff]
  rfl

theorem decimal_iff : decimalBits? p raw = some bits ↔ Decimal raw ∧ bits = rounded p raw := by
  unfold decimalBits? Vive.Surface.decimalOr? Decimal magnitude
  rw [minus]
  dsimp only
  generalize Vive.Surface.lex "" (if raw.startsWith "-" then raw.drop 1 else raw) 1 = tokens
  rcases tokens with err | ⟨_ | ⟨t, _ | ⟨eof, _ | ⟨last,rest⟩⟩⟩⟩
  all_goals try {change none = some bits ↔ _; simp}
  change (do guard (t.text == magnitude raw && t.isBase10); return rounded p raw) = some bits ↔ _
  simp [guard,Option.bind_eq_some,magnitude]; exact fun _ _ => eq_comm

/-- The two decimal numerals meet the slash with no intervening space.
    The optional minus belongs to the ratio, including a zero numerator. -/
def Ratio (raw : String) (n d : Nat) : Prop :=
  ∃ a slash b eof, Vive.Surface.lex "" (magnitude raw) 1 = .ok #[a,slash,b,eof] ∧
    a.isBase10 ∧ b.isBase10 ∧ slash.text = "/" ∧ a.text ++ "/" ++ b.text = magnitude raw ∧
    Grammar.Lexical.Integer a.text n ∧ Grammar.Lexical.Integer b.text d ∧ 0 < d

theorem Ratio.not_decimal (r : Ratio raw n d) : ¬ Decimal raw := by
  obtain ⟨_,_,_,_,eq,_⟩ := r
  simp [Decimal,eq]

theorem Ratio.positive (r : Ratio raw n d) : 0 < d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hd⟩ := r
  exact hd

def Literal (raw : String) : Prop := Decimal raw ∨ ∃ n d, Ratio raw n d

/-- The value of an admitted spelling, computed from its decimal digits. -/
def encoded (p : IEEE.Precision) (raw : String) : IEEE.Raw p :=
  let value := fun (t : Vive.Surface.Token) => (Vive.Surface.number.value? t.text).getD 0
  match Vive.Surface.lex "" (magnitude raw) 1 with
  | .ok #[a,_,b,_] => IEEE.pack p (raw.startsWith "-") (value a) (value b) 0
  | _ => rounded p raw

theorem Decimal.encoding (ok : Decimal raw) (p : IEEE.Precision) : encoded p raw = rounded p raw := by
  obtain ⟨a,e,eq,_⟩ := ok
  rw [encoded,eq]; rfl

theorem Ratio.encoding (ok : Ratio raw n d) (p : IEEE.Precision) :
    encoded p raw = IEEE.pack p (raw.startsWith "-") n d 0 := by
  obtain ⟨a,s,b,e,eq,_,_,_,_,x,y,_⟩ := ok
  rw [encoded,eq]
  change IEEE.pack p _ ((Vive.Surface.number.value? a.text).getD 0)
    ((Vive.Surface.number.value? b.text).getD 0) 0 = _
  rw [(Grammar.Lexical.Integer.value_iff ..).mpr x,(Grammar.Lexical.Integer.value_iff ..).mpr y]
  rfl

private theorem floating_cases : floatingBits? p raw = some bits ↔
    (Decimal raw ∧ bits = rounded p raw) ∨
    ∃ n d, Ratio raw n d ∧ bits = IEEE.pack p (raw.startsWith "-") n d 0 := by
  unfold floatingBits? Vive.Surface.decimalOr? Decimal Ratio magnitude
  rw [minus]
  dsimp only
  generalize Vive.Surface.lex "" (if raw.startsWith "-" then raw.drop 1 else raw) 1 = tokens
  rcases tokens with err | ⟨_ | ⟨a, _ | ⟨slash, _ | ⟨b, _ | ⟨eof, _ | ⟨last,rest⟩⟩⟩⟩⟩⟩
  all_goals try {change none = some bits ↔ _; simp}
  · change (do guard (a.text == magnitude raw && a.isBase10); return rounded p raw) = some bits ↔ _
    simp [guard,Option.bind_eq_some,magnitude]; exact fun _ _ => eq_comm
  · change (do
      guard (a.isBase10 && b.isBase10 && slash.text == "/" && a.text ++ "/" ++ b.text == magnitude raw)
      let x ← Vive.Surface.number.value? a.text
      let y ← Vive.Surface.number.value? b.text
      guard (0 < y)
      return IEEE.pack p (raw.startsWith "-") x y 0) = some bits ↔ _
    simp [guard,Option.bind_eq_some,Grammar.Lexical.Integer.value_iff,magnitude]
    constructor
    · rintro ⟨⟨ha,hb,hs,hm⟩,n,x,d,y,pos,rfl⟩
      exact ⟨n,d,⟨a,slash,b,⟨rfl,rfl,rfl⟩,ha,hb,hs,hm,x,y,Nat.pos_of_ne_zero pos⟩,rfl⟩
    · rintro ⟨n,d,⟨_,_,_,⟨rfl,rfl,rfl⟩,ha,hb,hs,hm,x,y,pos⟩,rfl⟩
      exact ⟨⟨ha,hb,hs,hm⟩,n,x,d,y,Nat.ne_of_gt pos,rfl⟩

theorem encoded_iff : floatingBits? p raw = some bits ↔ Literal raw ∧ bits = encoded p raw := by
  rw [floating_cases]
  constructor
  · rintro (⟨h,rfl⟩ | ⟨n,d,h,rfl⟩)
    · exact ⟨.inl h,(h.encoding p).symm⟩
    · exact ⟨.inr ⟨n,d,h⟩,(h.encoding p).symm⟩
  · rintro ⟨h | ⟨n,d,h⟩,rfl⟩
    · exact .inl ⟨h,h.encoding p⟩
    · exact .inr ⟨n,d,h,h.encoding p⟩

theorem floating_iff (codes : Codes) (col : String) :
    cell codes site ⟨col,label,.floating p⟩ raw = .ok text ↔
      Literal raw ∧ text = toString (encoded p raw).toNat := by
  rw [cell_ok]
  unfold cellValue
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
