-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.HeaderKinds
import ViveProofs.Grammar.Lexer.Ascii
import ViveProofs.Text.StripPrefix
import ViveProofs.Text.UTF8.Scalar

/-! Recognition of a keyword at the start of a physical source
    window. Its separator is a nonempty maximal whitespace run.
    The next window has the exact remaining source and offset. -/
namespace ViveProofs.CoreSyntax.Headers.Prefix
open Vive.Source.RowHead (after? firstByte)
open Vive.Surface.Lexer (byteAt)
open Text (Suffix window width utf8)

def Gap (xs : List Char) := xs.head?.any Char.isWhitespace

def Word (key : String) (raw used tail : List Char) :=
  ∃ rest, raw = key.toList ++ rest ∧ Gap rest ∧ used = key.toList ++ rest.takeWhile Char.isWhitespace ∧
    tail = rest.dropWhile Char.isWhitespace

theorem Word.split (h : Word key raw used tail) : used ++ tail = raw := by
  obtain ⟨_,rfl,_,rfl,rfl⟩ := h
  rw [List.append_assoc,List.takeWhile_append_dropWhile]

theorem Word.after (h : Word key raw used tail) (src : Suffix text at_ (raw++extra)) :
    Suffix text (at_+width used) (tail++extra) := by
  rw [←h.split,List.append_assoc] at src; exact src.advance

private theorem gap (src : Suffix text i (xs++ys)) :
    ((window text i xs).trimLeft.startPos != (window text i xs).startPos) ↔ Gap xs := by
  rw [src.trimLeft_window]
  cases xs with
  | nil => simp [Gap,window]
  | cons c cs =>
    by_cases white : c.isWhitespace
    · have live : (c::cs).takeWhile Char.isWhitespace ≠ [] := by simp [white]
      have used := Text.width_pos live
      simp only [window,bne_iff_ne,ne_eq,String.Pos.mk.injEq,Gap,List.head?_cons,Option.any_some,white,iff_true]
      omega
    · simp [window,Gap,white]

private theorem afterWord (src : Suffix text i (xs++extra)) (eq : xs = pre++tail) :
    Suffix text (i+width pre) (tail++extra) := by
  rw [eq,List.append_assoc] at src; exact src.advance

private theorem sameStart {key : String} (src : Suffix text i (raw++extra)) (word : raw = key.toList ++ rest) :
    key.isEmpty || firstByte (window text i raw) == byteAt key 0 := by
  cases key with
  | mk chars =>
    cases chars with
    | nil => exact Bool.or_eq_true_iff.mpr (.inl rfl)
    | cons c cs =>
      change raw = c :: (cs ++ rest) at word
      subst raw
      apply Bool.or_eq_true_iff.mpr
      right
      exact beq_iff_eq.mpr (src.byte.trans (Suffix.start (String.mk (c::cs))).byte.symm)

theorem matched {s key : String} :
    Vive.Source.RowHead.byteMatch s i key ↔ ∃ (stop : i + key.utf8ByteSize ≤ s.utf8ByteSize),
      ∀ j (hj : j < key.utf8ByteSize), s.getUtf8Byte (i+j) (by omega) = key.getUtf8Byte j hj := by
  unfold Vive.Source.RowHead.byteMatch
  split
  · simp_all only [Nat.all_eq_finRange_all,List.all_eq_true,Fin.forall_iff,List.finRange,List.mem_ofFn,
      exists_eq,true_implies,beq_iff_eq,exists_true_left]
  · exact ⟨by simp,by rintro ⟨_,_⟩; contradiction⟩

private theorem bounded {key : String} (src : Suffix text i (raw++extra)) :
    key.endPos.byteIdx ≤ (window text i raw).bsize ∧ Vive.Source.RowHead.byteMatch text i key ↔
      ∃ rest, raw = key.toList ++ rest := by
  change key.utf8ByteSize ≤ i + width raw - i ∧ _ ↔ _
  have word : key.toList <+: raw ↔ ∃ rest, raw = key.toList ++ rest := by simp [List.IsPrefix,eq_comm]
  rw [Nat.add_sub_cancel_left,matched,←word,←Text.UTF8.prefix_iff,List.isPrefix_iff_getElem]
  have n : (utf8 key.toList).length = key.utf8ByteSize := Text.encoded_length _
  have length_ := Text.encoded_length raw
  constructor
  · rintro ⟨room,stop,h⟩
    refine ⟨by omega,?_⟩
    intro j hj
    rw [←src.encodedByte (by omega)]
    exact (h j (by omega)).symm
  · rintro ⟨room,h⟩
    have stop : i + key.utf8ByteSize ≤ text.utf8ByteSize := by rw [src.size,Text.width_append]; omega
    refine ⟨by omega,stop,?_⟩
    intro j hj
    rw [src.encodedByte _ (by omega)]
    exact (h j (by omega)).symm

/-- The byte bound keeps the match inside this physical row. -/
theorem dropPrefix_eq (src : Suffix text i (raw++extra)) :
    Vive.Source.RowHead.dropPrefix? (window text i raw) key = (window text i raw).dropPrefix? key.toSubstring := by
  simp only [Vive.Source.RowHead.dropPrefix?,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  split
  next hit =>
    obtain ⟨rest,eq⟩ := (bounded src).mp hit.2
    symm
    refine (src.dropPrefix_window key).mpr ⟨rest,eq,?_⟩
    simp [window,eq,Text.width_append,Nat.add_assoc]
    rfl
  next miss =>
    cases hit : (window text i raw).dropPrefix? key.toSubstring with
    | none => rfl
    | some tail =>
      obtain ⟨rest,eq,_⟩ := (src.dropPrefix_window key).mp hit
      exact (miss ⟨sameStart src eq,(bounded src).mpr ⟨rest,eq⟩⟩).elim

theorem match_iff (src : Suffix text i (raw++extra)) :
    (Vive.Source.RowHead.dropPrefix? (window text i raw) key).isSome ↔ ∃ tail, raw = key.toList ++ tail := by
  simp only [dropPrefix_eq src,Option.isSome_iff_exists,src.dropPrefix_window]
  rw [exists_comm]
  simp

theorem after_iff (src : Suffix text i (raw++extra)) :
    after? (window text i raw) key = some next_ ↔
      ∃ used tail, Word key raw used tail ∧ next_ = window text (i+width used) tail := by
  classical
  unfold after?
  rw [dropPrefix_eq src]
  simp only [bind,Option.bind_eq_some]
  constructor
  · rintro ⟨right,hit,read⟩
    obtain ⟨rest,eq,rfl⟩ := (src.dropPrefix_window key).mp hit
    have field := afterWord src eq
    simp only [gap field] at read
    rw [field.trimLeft_window] at read
    split at read
    next has =>
      cases read
      refine ⟨_,_,⟨rest,eq,has,rfl,rfl⟩,?_⟩
      simp [Nat.add_assoc]
    next => cases read
  · rintro ⟨used,tail,⟨rest,eq,ok,rfl,rfl⟩,rfl⟩
    have field := afterWord src eq
    refine ⟨_,(src.dropPrefix_window key).mpr ⟨rest,eq,rfl⟩,?_⟩
    simp only [(gap field).mpr ok,↓reduceIte]
    rw [field.trimLeft_window,Text.width_append,Nat.add_assoc]

end ViveProofs.CoreSyntax.Headers.Prefix
