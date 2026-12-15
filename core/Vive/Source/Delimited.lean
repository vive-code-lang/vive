-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Scan
import Vive.Text.Extract

/-! Header separators and leading markers each occupy one Unicode scalar.
    The readers share scalar scans for delimited fields and annotations. -/
namespace Vive.Source

/-- Only the first colon separates a slot name from its type. A symbolic
    width can use a qualified member such as `Axis::Last`. -/
@[inline] def annotation? (token : String) : Option (String × String) :=
  Text.splitFirst? token ':'

/-- An override can put a single colon before the member separator. -/
@[inline] def memberParts? (word : String) : Option (String × String) :=
  let i := Text.findPair word ':'
  if i == word.utf8ByteSize then none else
    let key := word.extract ⟨i+2⟩ word.endPos
    if Text.hasPair key ':' then none else some (word.extract 0 ⟨i⟩,key)

/-- Split on one scalar, preserving empty fields. -/
abbrev splitFields (s : String) (c : Char) := s.splitOn (String.mk [c])

@[inline] private def splitChar (s : String) (c : Char) :=
  let i := Text.scan s (· != c)
  if i == s.utf8ByteSize then [s] else s.splitAux (· == c) 0 ⟨i⟩ []

private theorem splitFields_aux (s : String) (c : Char) (b i : String.Pos) (acc : List String) :
    s.splitOnAux (String.singleton c) b i 0 acc = s.splitAux (· == c) b i acc := by
  have start : (String.singleton c).get 0 = c := rfl
  have next : (String.singleton c).next 0 = ⟨c.utf8Size⟩ := by
    rw [String.next,start]
    exact congrArg String.Pos.mk (Nat.zero_add _)
  have last : (String.singleton c).atEnd ⟨c.utf8Size⟩ := by
    change decide (0 + c.utf8Size ≤ c.utf8Size)
    simp
  induction b,i,acc using String.splitAux.induct s (· == c) <;>
    rw [String.splitOnAux.eq_1,String.splitAux.eq_1]
  · simp_all
  · rename_i b i acc live _ same _ ih
    have previous : s.next i - (⟨c.utf8Size⟩ : String.Pos) = i := by
      exact congrArg String.Pos.mk (by simp [String.next,eq_of_beq same])
    simp_all
    exact ih
  · rename_i b i acc live _ other ih
    have sub : i - 0 = i := by cases i; rfl
    simp_all

/-- A single scalar separator uses the ordinary character splitter. -/
theorem splitOn_singleton (s : String) (c : Char) :
    s.splitOn (String.singleton c) = s.split (· == c) := by
  rw [String.splitOn,if_neg (by intro e; cases congrArg String.toList (eq_of_beq e))]
  exact splitFields_aux s c 0 0 []

private theorem splitPrefix (s : String) (c : Char) (i : String.Pos) :
    s.splitAux (· == c) 0 i [] = s.splitAux (· == c) 0 ⟨Text.scan s (· != c) i.byteIdx⟩ [] := by
  change _ = s.splitAux (· == c) 0 (Substring.takeWhileAux s s.endPos (· != c) i) []
  induction i using Substring.takeWhileAux.induct s s.endPos (· != c) <;> rw [Substring.takeWhileAux.eq_1]
  · rename_i live _ _ _
    rw [String.splitAux.eq_1, dif_neg (show ¬s.atEnd _ from by simp_all [String.atEnd,String.endPos])]
    simp_all
  · simp_all
  · rename_i done
    rw [dif_neg done]

@[csimp] private theorem splitFields_eq : splitFields = splitChar := by
  funext s c
  change s.splitOn (String.singleton c) = _
  rw [splitOn_singleton]
  change s.splitAux (· == c) 0 ⟨0⟩ [] = _
  rw [splitPrefix s c ⟨0⟩]
  dsimp only [splitChar]
  split
  · rename_i full
    rw [eq_of_beq full,String.splitAux.eq_1,dif_pos (by simp [String.atEnd])]
    change [s.extract 0 s.endPos] = [s]
    rw [Text.extractAll]
  · rfl

/-- An empty token has no leading marker. -/
abbrev hasMarker (s : String) (c : Char) := s.startsWith (String.mk [c])

@[inline] private def startsWithChar (s : String) (c : Char) := s.front == c && !s.isEmpty

private theorem end_ne_zero (d : Char) (ds : List Char) : (String.mk (d :: ds)).endPos ≠ 0 := by
  intro h
  have eq := congrArg String.Pos.byteIdx h
  change String.utf8ByteSize.go ds + d.utf8Size = 0 at eq
  have := d.utf8Size_pos
  omega

private theorem take_first (d : Char) (ds : List Char) :
    (String.mk (d :: ds)).toSubstring.take 1 = ⟨String.mk (d :: ds),0,⟨d.utf8Size⟩⟩ := by
  let s := String.mk (d :: ds)
  have ne : (0 : String.Pos) ≠ s.endPos := Ne.symm (end_ne_zero d ds)
  have get : s.get 0 = d := rfl
  change (⟨s,0,0 + s.toSubstring.next 0⟩ : Substring) = ⟨s,0,⟨d.utf8Size⟩⟩
  have zero (p : String.Pos) : 0 + p = p := String.Pos.ext (Nat.zero_add _)
  simp [Substring.next,String.toSubstring,zero,ne,String.next,get]

@[csimp] private theorem hasMarker_eq : hasMarker = startsWithChar := by
  funext s c
  obtain ⟨_ | ⟨d,ds⟩⟩ := s
  · change (decide (0 = 0 + c.utf8Size) && _) = (_ && false)
    simp [Nat.ne_of_lt c.utf8Size_pos]
  unfold hasMarker startsWithChar String.startsWith
  have nonempty : (String.mk (d :: ds)).isEmpty = false := by simp [String.isEmpty,end_ne_zero]
  rw [nonempty]
  change ((String.mk (d :: ds)).toSubstring.take 1 == (String.mk [c]).toSubstring) = (d == c && true)
  rw [take_first]
  -- The substring comparison checks the byte widths before comparing the scalars.
  change (decide (d.utf8Size = 0 + c.utf8Size) &&
    (decide (0 + d.utf8Size ≤ String.utf8ByteSize.go ds + d.utf8Size) &&
     decide (0 + d.utf8Size ≤ 0 + c.utf8Size) &&
     String.substrEq.loop (String.mk (d :: ds)) (String.mk [c]) 0 0 ⟨0 + d.utf8Size⟩)) = _
  simp only [Nat.zero_add]
  rw [String.substrEq.loop.eq_1,dif_pos (show (0 : String.Pos).byteIdx < d.utf8Size from d.utf8Size_pos),
    show (String.mk (d :: ds)).get 0 = d from rfl,show (String.mk [c]).get 0 = c from rfl]
  dsimp only
  rw [String.substrEq.loop.eq_1]
  apply Bool.eq_iff_iff.mpr
  by_cases same : d = c <;> simp [same]

end Vive.Source
