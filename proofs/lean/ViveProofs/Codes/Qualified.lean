-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Header

namespace ViveProofs.Codes

open Vive.Surface.Frame
open Vive.Surface (Token)

open Grammar.Lexical (Name name_iff)
open Text (Suffix width shift_pos)

/-- Both parts of a qualified member are source names. Their separator
    occurs exactly once, including when a member was interpolated. -/
theorem plain (h : Name s) : ':' ∉ s.toList := h.excludes (by
  unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
  decide)

private theorem no_colon (h : Name s) : s.contains ':' = false := by
  cases hit : s.contains ':' with
  | false => rfl
  | true => exact (plain h ((Text.contains_iff ..).mp hit)).elim

theorem unjoined (h : Name s) : Codes.qualified? s = none := by
  simp [Codes.qualified?,no_colon h,guard]

theorem unjoinedLabel (h : Name s) : CodeLabel.joined? s codes = none := by
  simp [CodeLabel.joined?,no_colon h,guard]

private def aux (s : String) (b i : Nat) (acc : List String) := s.splitOnAux "::" ⟨b⟩ ⟨i⟩ 0 acc

private theorem skip (h : Suffix s i (xs ++ ys)) (ok : ':' ∉ xs) : aux s b i acc = aux s b (i+width xs) acc := by
  induction xs generalizing i with
  | nil => simp
  | cons c cs ih =>
    have inside : ¬s.atEnd ⟨i⟩ := fun e => Nat.not_le.mpr h.inside (of_decide_eq_true e)
    have neq : ¬ (s.get ⟨i⟩ == "::".get 0) := by
      rw [h.char,show "::".get 0 = ':' from rfl]
      intro bad; exact ok (by simp [eq_of_beq bad])
    have more : ':' ∉ cs := fun mem => ok (List.mem_cons_of_mem _ mem)
    rw [aux,String.splitOnAux.eq_1,if_neg inside,if_neg neq]
    change aux s b (s.next ⟨i⟩).byteIdx acc = _
    rw [h.next,ih h.tail more,Text.width_cons,Nat.add_assoc]

private theorem step (h : Suffix s i (':'::cs)) :
    ¬s.atEnd ⟨i⟩ ∧ s.get ⟨i⟩ = ':' ∧ s.next ⟨i⟩ = ⟨i+1⟩ := by
  refine ⟨fun e => Nat.not_le.mpr h.inside (of_decide_eq_true e),h.char,?_⟩
  rw [String.next,h.char]
  rfl

private theorem turn (h : Suffix s i (':'::':'::cs)) :
    aux s b i acc = aux s (i+2) (i+2) (s.extract ⟨b⟩ ⟨i⟩ :: acc) := by
  have first := step h
  have second := step (show Suffix s (i+1) (':'::cs) from h.tail)
  have sub : (⟨i+2⟩ : String.Pos) - ⟨2⟩ = ⟨i⟩ := congrArg String.Pos.mk (Nat.add_sub_cancel i 2)
  rw [aux,String.splitOnAux.eq_1,if_neg first.1,first.2.1,first.2.2]
  change s.splitOnAux "::" ⟨b⟩ ⟨i+1⟩ ⟨1⟩ acc = _
  rw [String.splitOnAux.eq_1,if_neg second.1,second.2.1,second.2.2]
  change aux s (i+2) (i+2) (s.extract ⟨b⟩ ((⟨i+2⟩ : String.Pos) - ⟨2⟩) :: acc) = _
  rw [sub]

private theorem end_ (h : Suffix s i cs) (ok : ':' ∉ cs) : aux s i i acc = (String.mk cs :: acc).reverse := by
  have win : Suffix s i (cs ++ []) := by simpa
  have done_ : s.atEnd ⟨i+width cs⟩ := decide_eq_true (Nat.le_of_eq win.advance.empty.symm)
  rw [skip win ok,aux,String.splitOnAux.eq_1,if_pos done_,win.extract]

theorem split (a b : String) (left : ':' ∉ a.toList) (right : ':' ∉ b.toList) :
    (a ++ "::" ++ b).splitOn "::" = [a,b] := by
  let s := a ++ "::" ++ b
  have h : Suffix s 0 (a.toList ++ ':'::':'::b.toList) := by
    have chars : s.toList = a.toList ++ ':'::':'::b.toList := by simp [s]
    rw [←chars]; exact Suffix.start _
  change aux s 0 0 [] = _
  have sep := h.advance
  rw [skip h left,turn sep,h.extract]
  have last : Suffix s (0+width a.toList+2) b.toList := sep.tail.tail
  rw [end_ last right]
  rfl

theorem joined {family member : String} (a : Name family) (b : Name member) : Codes.qualified? (family ++ "::" ++ member) = some (family,member) := by
  have colon : (family ++ "::" ++ member).contains ':' := (Text.contains_iff ..).mpr (by simp)
  have f := (name_iff _).mpr a
  have m := (name_iff _).mpr b
  simp [Codes.qualified?,colon,split _ _ (plain a) (plain b),f,m,guard]

end ViveProofs.Codes
