-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Encoding
import ViveProofs.Grammar.Lexer.Ascii

/-! Line feeds and multibyte characters in the source index have the
    coordinates obtained by summing scalar widths in the original text. -/
namespace ViveProofs.Text.Coordinates

open Vive.Source.Encoding
open Grammar.Lexer (Ascii)

def width16 (cs : List Char) := (cs.map units).sum

@[simp] theorem width16_nil : width16 [] = 0 := rfl

@[simp] theorem width16_cons (c : Char) (cs : List Char) :
    width16 (c::cs) = units c + width16 cs := by simp [width16]

@[simp] theorem width16_append (xs ys : List Char) :
    width16 (xs ++ ys) = width16 xs + width16 ys := by
  induction xs <;> simp [*,Nat.add_assoc]

def count (cs : List Char) : Offset := ⟨cs.length,width cs,width16 cs⟩

def advance (p : Offset) (cs : List Char) : Offset :=
  ⟨p.scalar+cs.length,p.byte+width cs,p.utf16+width16 cs⟩

@[simp] theorem advance_nil (p : Offset) : advance p [] = p := rfl

@[simp] theorem advance_cons (p : Offset) (c : Char) (cs : List Char) :
    advance p (c::cs) = advance (Wide.mk p c).after cs := by
  simp [advance,Wide.after,Nat.add_assoc,Nat.add_comm 1]

@[simp] theorem advance_zero (cs : List Char) : advance default cs = count cs := by
  simp [advance,count,show (default : Offset) = ⟨0,0,0⟩ from rfl]

def lines (origin : Offset → α) (p : Offset) : List Char → List α
  | [] => []
  | c::cs =>
    let next := (Wide.mk p c).after
    if c = '\n' then origin next :: lines origin next cs else lines origin next cs

def marks (p : Offset) : List Char → List Wide
  | [] => []
  | c::cs =>
    let w : Wide := ⟨p,c⟩
    if Ascii c then marks w.after cs else w :: marks w.after cs

theorem thin (c : Char) (h : Ascii c) : units c = 1 := by
  have small : c.val.toNat < 128 := h
  unfold units
  change (if c.val.toNat ≤ 65535 then 1 else 2) = 1
  rw [if_pos (by omega)]

theorem ascii_after (p : Offset) (h : Ascii c) : (Wide.mk p c).after = p.shift 1 := by
  simp [Wide.after,Offset.shift,h.size,thin _ h]

private theorem lead_ascii (c : Char) : lead c < 128 ↔ Ascii c := by
  change (lead c).toNat < 128 ↔ _
  by_cases h : Ascii c
  · rw [h.lead,h.value];rfl
  · have high := Grammar.Lexer.wide_lead h
    exact iff_of_false (by omega) h

private theorem read (origin : Offset → α) (cs : List Char) (suf : Suffix text i cs)
    (base : Offset) (past : base.byte ≤ i) (starts : Array α) (wide : Array Wide) :
    let p := base.shift (i-base.byte)
    let result := scan text origin i base starts wide
    result.1.toList = starts.toList ++ lines origin p cs ∧
      result.2.toList = wide.toList ++ marks p cs := by
  induction cs generalizing i base starts wide with
  | nil =>
    have bound : ¬i < text.utf8ByteSize := by rw [suf.empty];omega
    rw [scan,dif_neg bound]
    simp [lines,marks]
  | cons c cs ih =>
    rw [scan,dif_pos suf.inside,suf.getByte]
    let p := base.shift (i-base.byte)
    let w : Wide := ⟨p,c⟩
    have byte : w.after.byte = i+c.utf8Size := by simp [w,p,Offset.shift,Wide.after,past]
    by_cases h : Ascii c
    · rw [if_pos ((lead_ascii c).mpr h)]
      have next : base.shift (i+1-base.byte) = w.after := by
        rw [show w.after = p.shift 1 from ascii_after p h]
        simp only [p,Offset.shift,Offset.mk.injEq]
        omega
      have tail : Suffix text (i+1) cs := by simpa [h.size] using suf.tail
      have facts := ih tail base (by omega)
      have lf : lead c = '\n'.toNat.toUInt8 ↔ c = '\n' := Grammar.Lexer.lead_eq (by decide)
      simp only [lines,marks,h,if_true,beq_iff_eq,lf]
      split <;> simp [facts,next,w,p]
    · simp only [if_neg (mt (lead_ascii c).mp h),suf.char]
      have notLF : c ≠ '\n' := by rintro rfl; exact h (by decide)
      have facts := ih suf.tail w.after (Nat.le_of_eq byte) starts (wide.push w)
      have next : w.after.shift (i+c.utf8Size-w.after.byte) = w.after := by
        rw [byte,Nat.sub_self];rfl
      simpa [lines,marks,h,notLF,next,w,p] using facts

theorem indexed (text : String) (origin : Offset → α) :
    let result := index text origin
    result.1.toList = origin default :: lines origin default text.toList ∧
      result.2.toList = marks default text.toList := by
  simpa [index] using read origin text.toList (Suffix.start text) default (Nat.le_refl 0) #[origin default] #[]

end ViveProofs.Text.Coordinates
