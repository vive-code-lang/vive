-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Index

/-! Relative line ordinals order the byte positions in a physical
    file. Advancing by the inspected scalar prefix moves by its LF
    count in rows and its UTF-8 width in bytes. -/
namespace ViveProofs.CoreSyntax.Comments
open Text (Suffix width)
open Vive.Source.Rows (Row)
open File (Stream Document)

private theorem ordered_prefix (a : pre <+: xs) (b : more <+: xs) (size : width pre ≤ width more) : pre <+: more := by
  rcases List.prefix_or_prefix_of_prefix a b with ok | ⟨extra,rfl⟩
  · exact ok
  have empty : extra = [] := by
    by_cases e : extra = []
    · exact e
    have := Text.width_pos e
    rw [Text.width_append] at size
    omega
  simp [empty]

theorem between (lo : Suffix s i xs) (hi : Suffix s j ys) (ordered : i ≤ j) :
    ∃ part, xs = part ++ ys ∧ i + width part = j := by
  obtain ⟨a,initial,rfl⟩ := lo
  obtain ⟨b,final_,rfl⟩ := hi
  have src : a ++ xs = b ++ ys := congrArg String.toList (initial.symm.trans final_)
  obtain ⟨middle,rfl⟩ := ordered_prefix (show a <+: a ++ xs from ⟨xs,rfl⟩) ⟨ys,src.symm⟩ ordered
  exact ⟨middle,by simpa using src,by simp⟩

def Point (s : String) (pos ordinal : Nat) :=
  ∃ pre rest, s = String.mk (pre ++ rest) ∧ pos = width pre ∧ ordinal = pre.count '\n' + 1

theorem Point.start : Point s 0 1 := ⟨[],s.toList,rfl,rfl,rfl⟩

theorem Point.within (p : Point s pos n) : pos ≤ s.utf8ByteSize := by
  obtain ⟨pre,rest,rfl,rfl,_⟩ := p
  change width pre ≤ width (pre++rest)
  simp

theorem Point.before (a : Point s i m) (b : Point s j n) (earlier : m < n) : i ≤ j := by
  obtain ⟨pre,rest,start_,rfl,rfl⟩ := a
  obtain ⟨next_,tail,stop_,rfl,rfl⟩ := b
  have src : pre ++ rest = next_ ++ tail := congrArg String.toList (start_.symm.trans stop_)
  rcases List.prefix_or_prefix_of_prefix (show pre <+: pre ++ rest from ⟨_,rfl⟩)
      (show next_ <+: pre ++ rest from ⟨tail,src.symm⟩) with ⟨cut,rfl⟩ | ⟨cut,rfl⟩
  · simp
  · rw [List.count_append] at earlier; omega

theorem Point.advance (p : Point s pos n) (src : Suffix s pos (part ++ tail)) :
    Point s (pos+width part) (n+part.count '\n') := by
  obtain ⟨pre,rest,start_,eq,rfl⟩ := p
  obtain ⟨gap,suffix,len⟩ := between (show Suffix s pos rest from ⟨pre,start_,eq⟩) src (Nat.le_refl _)
  have empty : gap = [] := by
    by_cases e : gap = []
    · exact e
    have := Text.width_pos e
    omega
  rw [empty,List.nil_append] at suffix
  exact ⟨pre++part,tail,by simp [start_,suffix],by simp [eq],by simp [Nat.add_assoc,Nat.add_comm]⟩

def Positions (s : String) (n : Nat) : List Row → Prop
  | [] => True
  | r::rs => Point s r.slice.startPos.byteIdx n ∧ Positions s (n+1) rs

private theorem points (h : Stream s cursor chars rows stop) (src : Suffix s cursor.byte chars)
    (p : Point s cursor.byte n) : Positions s n rows := by
  induction h generalizing n with
  | done => trivial
  | last _ _ => exact ⟨p,by trivial⟩
  | @more _ part _ _ _ clean tail ih =>
    have after_ := (p.advance src).advance (part:=['\n']) src.advance
    have noLF := List.count_eq_zero.mpr clean
    simp only [Text.width_cons,Text.width_nil,Nat.add_zero,List.count_cons_self,List.count_nil,noLF] at after_
    exact ⟨p,ih src.advance.tail after_⟩

theorem positioned (doc : Document s rows stop) : Positions s 1 rows :=
  points doc (Suffix.start s) .start

end ViveProofs.CoreSyntax.Comments
