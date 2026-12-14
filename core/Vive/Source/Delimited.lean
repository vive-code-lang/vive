-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Scan

/-! Header separators and leading markers each occupy one Unicode scalar.
    The readers share scalar scans for delimited fields and annotations. -/
namespace Vive.Source

/-- Only the first colon separates a slot name from its type. A symbolic
    width can use a qualified member such as `Axis::Last`. -/
@[inline] def annotation? (token : String) : Option (String × String) :=
  let pos := Vive.Text.scan token (· != ':')
  if pos == token.utf8ByteSize then none else
    some (token.extract 0 ⟨pos⟩,token.extract ⟨pos+1⟩ token.endPos)

/-- Split on one scalar, preserving empty fields. -/
abbrev splitFields (s : String) (c : Char) := s.splitOn (String.mk [c])

/-- The end test also supplies the bound for both scalar reads. -/
private def splitAux (s : String) (c : Char) (b i : String.Pos) (acc : List String) : List String :=
  if h : s.atEnd i then (s.extract b i :: acc).reverse
  else
    let j := s.next' i h
    if s.get' i h == c then splitAux s c j j (s.extract b i :: acc)
    else splitAux s c b j acc
termination_by s.endPos.1 - i.1
decreasing_by all_goals exact Nat.sub_lt_sub_left (Nat.gt_of_not_le (mt decide_eq_true h)) (String.lt_next s _)

@[inline] private def splitChar (s : String) (c : Char) := splitAux s c 0 0 []

private theorem splitFields_aux (s : String) (c : Char) (b i : String.Pos) (acc : List String) :
    s.splitOnAux (String.singleton c) b i 0 acc = splitAux s c b i acc := by
  have start : (String.singleton c).get 0 = c := rfl
  have next : (String.singleton c).next 0 = ⟨c.utf8Size⟩ := by
    rw [String.next,start]
    exact congrArg String.Pos.mk (Nat.zero_add _)
  have last : (String.singleton c).atEnd ⟨c.utf8Size⟩ := by
    change decide (0 + c.utf8Size ≤ c.utf8Size)
    simp
  rw [String.splitOnAux.eq_1,splitAux.eq_1]
  by_cases end_ : s.atEnd i
  · simp [end_]
  have access : s.get' i end_ = s.get i := rfl
  have step : s.next' i end_ = s.next i := rfl
  rw [if_neg end_,dif_neg end_,start,access,step]
  by_cases same : s.get i == c
  · have previous : s.next i - (⟨c.utf8Size⟩ : String.Pos) = i := by
      exact congrArg String.Pos.mk (by simp [String.next,eq_of_beq same])
    simp only [same,if_true,next,last,previous]
    exact splitFields_aux s c (s.next i) (s.next i) (s.extract b i :: acc)
  · have sub : i - 0 = i := by cases i; rfl
    simp only [same,if_neg,sub]
    exact splitFields_aux s c b (s.next i) acc
termination_by s.endPos.1 - i.1
decreasing_by all_goals exact Nat.sub_lt_sub_left (Nat.gt_of_not_le (mt decide_eq_true end_)) (String.lt_next s _)

@[csimp] private theorem splitFields_eq : splitFields = splitChar := by
  funext s c
  have nonempty : ¬ (String.mk [c] == "") := by
    intro h
    have eq : [c] = [] := congrArg String.toList (eq_of_beq h)
    cases eq
  rw [splitFields,String.splitOn,if_neg nonempty]
  exact splitFields_aux s c 0 0 []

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
