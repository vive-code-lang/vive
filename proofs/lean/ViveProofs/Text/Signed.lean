-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Decimal
import ViveProofs.Text.Natural

/-! A nonempty decimal magnitude, optionally preceded by one minus
    sign. Leading zeros, including a signed zero, have their ordinary
    integer value. The only difference from String.toInt? in Lean
    4.19 is the empty magnitude after a sign. -/
namespace ViveProofs.Text
open Vive.Core (decimalInt?)

inductive Signed : String → Int → Prop where
  | plain (digits : Natural text n) : Signed text (Int.ofNat n)
  | minus (digits : Natural text n) : Signed ("-" ++ text) (-Int.ofNat n)

private theorem suffix_empty {i : String.Pos} (h : Suffix s i.byteIdx cs) :
    (⟨s,i,s.endPos⟩ : Substring).isEmpty ↔ cs = [] := by
  change (s.utf8ByteSize - i.byteIdx == 0) = true ↔ _
  rw [beq_iff_eq,h.size,Nat.add_sub_cancel_left]
  cases cs with
  | nil => simp
  | cons c cs => have := c.utf8Size_pos; simp; omega

private theorem magnitude {i : String.Pos} (h : Suffix s i.byteIdx cs) :
    (let sub : Substring := ⟨s,i,s.endPos⟩; if sub.isEmpty then none else sub.toNat?) = (String.mk cs).toNat? := by
  have digits : (⟨s,i,s.endPos⟩ : Substring).isNat ↔ ∀ c ∈ cs, Digit c := by
    simp only [Substring.isNat,Substring.all,Substring.any,Bool.not_eq_true',h.all]
    simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq]
    rfl
  have all : (String.mk cs).isNat ↔ cs ≠ [] ∧ ∀ c ∈ cs, Digit c := isNat_iff _
  simp only [suffix_empty h,Substring.toNat?,digits,String.toNat?,all]
  by_cases nil : cs = []
  · subst cs; rw [if_pos rfl]; rfl
  by_cases num : ∀ c ∈ cs, Digit c
  · rw [if_neg nil,if_pos (digits.mpr num),if_pos (all.mpr ⟨nil,num⟩)]
    change some (String.foldlAux decimalStep s s.endPos i 0) = some (String.foldl decimalStep 0 (String.mk cs))
    rw [h.foldl,String.foldl,(Suffix.start (String.mk cs)).foldl (i := 0)]
    rfl
  · rw [if_neg nil,if_neg (mt digits.mp num),if_neg (fun e => num (all.mp e).2)]

private theorem sign {s : String} : s.get 0 = '-' ↔ ∃ t, s = "-" ++ t := by
  constructor
  · intro h
    rcases s with ⟨_ | ⟨c,cs⟩⟩
    · contradiction
    · have first : (String.mk (c :: cs)).get 0 = c := (Suffix.start _).char
      rw [first] at h
      subst c
      exact ⟨String.mk cs,rfl⟩
  · rintro ⟨t,rfl⟩
    exact (Suffix.start _).char

private theorem read_minus (t : String) :
    decimalInt? ("-" ++ t) = t.toNat?.map (fun n => - Int.ofNat n) := by
  let s := "-" ++ t
  have src : Suffix s 0 ('-' :: t.toList) := Suffix.start _
  change decimalInt? s = _
  have left := magnitude (i := s.next 0) src.next_tail
  have mark : s.get 0 = '-' := src.char
  simp only [decimalInt?,mark,beq_self_eq_true,if_true,src.drop_one]
  change _ = (String.mk t.toList).toNat?.map _
  rw [←left]
  dsimp only
  split <;> rfl

private theorem Natural.no_sign (d : Natural s n) : s.get 0 ≠ '-' := by
  intro h
  obtain ⟨t,rfl⟩ := sign.mp h
  have bad := d.digits '-' (List.mem_cons_self ..)
  exact (show ¬ Digit '-' by unfold Digit; decide) bad

theorem decimalInt_iff : decimalInt? s = some n ↔ Signed s n := by
  constructor
  · intro h
    by_cases m : s.get 0 = '-'
    · obtain ⟨t,rfl⟩ := sign.mp m
      rw [read_minus] at h
      cases q : t.toNat? <;> simp [q] at h
      rw [←h]; exact .minus ((toNat_iff t).mp q)
    · rw [decimalInt?,if_neg (mt beq_iff_eq.mp m)] at h
      cases q : s.toNat? <;> simp [q] at h
      rw [←h]; exact .plain ((toNat_iff s).mp q)
  · intro d
    cases d with
    | plain num => simp [decimalInt?,num.no_sign,(toNat_iff _).mpr num]
    | minus num => rw [read_minus,(toNat_iff _).mpr num]; rfl

theorem decimalInt_minus : decimalInt? "-" = none := by
  change decimalInt? ("-" ++ "") = _
  rw [read_minus]; rfl

theorem decimalInt_other (ok : s ≠ "-") : decimalInt? s = s.toInt? := by
  unfold decimalInt? String.toInt?
  by_cases hit : s.get 0 = '-'
  · simp only [hit,beq_self_eq_true,if_true]
    obtain ⟨t,src⟩ := sign.mp hit
    have h : Suffix s 0 ('-' :: t.toList) := by rw [src]; exact Suffix.start _
    have full : t.toList ≠ [] := fun e => ok (src.trans (by cases t; cases e; rfl))
    rw [h.drop_one,if_neg (mt (suffix_empty (i := s.next 0) h.next_tail).mp full)]
    cases (⟨s,s.next 0,s.endPos⟩ : Substring).toNat? <;> rfl
  · simp [hit]

end ViveProofs.Text
