-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Header
import ViveProofs.CoreSyntax.Header.Symbols
import ViveProofs.Text.Split
import ViveProofs.Text.Qualified
import ViveProofs.Text.Prefix
import ViveProofs.Grammar.Lexer.Classes

namespace ViveProofs.Codes

open Vive.Surface.Frame
open Vive.Source (labelName)
open Vive.Surface (Token)

open Grammar.Lexical (Name name_iff)
open Text (Suffix width shift_pos)

/-- Both parts of a qualified member are source names. Their separator
    occurs exactly once, including when a member was interpolated. -/
theorem plain (h : Name s hyphen) : ':' ∉ s.toList := h.excludes (by
  unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
  cases hyphen <;> decide)

private theorem no_colon (h : Name s hyphen) : s.contains ':' = false := by
  cases hit : s.contains ':' with
  | false => rfl
  | true => exact (plain h ((Text.contains_iff ..).mp hit)).elim

theorem unjoinedText (no : s.contains ':' = false) : CodeLabel.joined? s codes = none := by
  have end_ : Vive.Text.scan s (· != ':') = s.utf8ByteSize := by
    rw [←Text.scan_contains] at no
    simpa using no
  have empty : Vive.Source.memberParts? s = none := by
    rw [Vive.Source.memberParts?,Vive.Text.findPair,end_]
    simp; omega
  rw [CodeLabel.joined?,Codes.parts?,empty]; rfl

theorem unjoinedLabel (h : Name s hyphen) : CodeLabel.joined? s codes = none :=
  unjoinedText (no_colon h)

/-- Linking can mark a family name without introducing a member separator. -/
theorem unjoinedSymbol (h : Name (Vive.SourceSlots.spelling s) hyphen) : CodeLabel.joined? s codes = none := by
  by_cases linked : Vive.SourceSlots.marked s
  · have free := plain h
    simp only [Vive.SourceSlots.spelling,linked,↓reduceIte] at free
    have no : ':' ∉ s.toList := by
      rw [(CoreSyntax.Header.marked s).mp linked]
      change ':' ∉ '#' :: '`' :: (s.drop 2).toList
      simp; exact free
    exact unjoinedText (Bool.eq_false_iff.mpr (mt (Text.contains_iff ..).mp no))
  · exact unjoinedLabel (hyphen:=hyphen) (by simpa [Vive.SourceSlots.spelling,linked] using h)

private theorem plainFront (h : Name s hyphen) : s.front ≠ '`' := by
  intro eq
  have first := h.initial
  rw [eq] at first
  exact (by unfold Grammar.Lexical.Initial; decide : ¬ Grammar.Lexical.Initial '`') first

theorem literalLabel (h : Name s hyphen) : labelName s = s := by
  simp [labelName,plainFront h]

theorem symbolLabel (h : Name (Vive.SourceSlots.spelling s) hyphen) : labelName s = s := by
  by_cases linked : Vive.SourceSlots.marked s
  · have mark : s.front = '#' := beq_iff_eq.mp (Bool.and_eq_true_iff.mp linked).1
    simp [labelName,mark]
  · exact literalLabel (by simpa [Vive.SourceSlots.spelling,linked] using h : Name s hyphen)

/-- Each component is an ordinary name or one complete protected name. -/
def FamilyName (s : String) :=
  ∃ xs, Text.Delimited '.' s.toList xs ∧
    ∀ x ∈ xs, Name x ∨ ∃ n, Name n true ∧ x.toList = '`' :: (n.toList ++ ['`'])

theorem memberName_iff (s : String) :
    Vive.Source.validMember s ↔ Name s ∨ ∃ n, Name n true ∧ s.toList = '`' :: (n.toList ++ ['`']) := by
  constructor
  · unfold Vive.Source.validMember
    split
    · rename_i tick
      unfold Vive.Source.memberName
      split
      · rename_i pair
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at pair
        intro valid
        refine .inr ⟨_,(name_iff _ true).mp valid,?_⟩
        have eq := congrArg String.toList (Text.enclosed s pair.1.2)
        simpa [pair.1.1,pair.2] using eq
      · exact fun h => (plainFront ((name_iff _ true).mp h) (beq_iff_eq.mp tick)).elim
    · exact fun h => .inl ((name_iff _).mp h)
  · rintro (h|⟨n,body,chars⟩)
    · simp [Vive.Source.validMember,plainFront h,(name_iff _).mpr h]
    · obtain ⟨first,size,last,eq⟩ := Text.delimiters chars
      change Vive.Identifier.inside s = n at eq
      simp [Vive.Source.validMember,Vive.Source.memberName,first,size,last,eq,(name_iff _ true).mpr body]

private theorem pieces (xs : Text.Delimited '.' cs parts) (dot : c ≠ '.') :
    c ∉ cs ↔ ∀ x ∈ parts, c ∉ x.toList := by
  induction xs with
  | last => simp
  | more _ _ ih => simp [dot,ih]

theorem FamilyName.simple (h : Name s) : FamilyName s := by
  have plain : '.' ∉ s.toList := h.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
  exact ⟨[s],.last plain,by simp [h]⟩

theorem literalPath (h : Name s) : Vive.Source.labelPath s = s := by
  have bare : ¬s.contains '`' := by
    rw [Text.contains_iff]
    exact h.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
  simp [Vive.Source.labelPath,bare]

theorem familyName_iff (s : String) : Vive.Source.validMemberPath s ↔ FamilyName s := by
  unfold Vive.Source.validMemberPath
  split
  · simp only [FamilyName,←Text.splitOn_iff,exists_eq_left',List.all_eq_true,memberName_iff]
    rfl
  · rename_i bare
    rw [Grammar.Lexical.namePath_iff]
    constructor
    · rintro ⟨xs,path,names⟩
      exact ⟨xs,path,fun x hx => .inl (names x hx)⟩
    · rintro ⟨xs,path,names⟩
      refine ⟨xs,path,fun x hx => ?_⟩
      rcases names x hx with h|⟨_,_,eq⟩
      · exact h
      · have no := (pieces path (c:='`') (by decide)).mp (mt (Text.contains_iff ..).mpr bare) x hx
        simp [-String.toList,eq] at no

theorem FamilyName.excludes (h : FamilyName s) (no : ¬ Grammar.Lexical.Subsequent c true)
    (dot : c ≠ '.') (tick : c ≠ '`') : c ∉ s.toList := by
  obtain ⟨_,path,names⟩ := h
  apply (pieces path dot).mpr
  intro x hx
  rcases names x hx with name|⟨_,name,eq⟩
  · exact (Grammar.Lexer.name_hyphen name).excludes no
  · simp [-String.toList,eq,tick,name.excludes no]

theorem FamilyName.unquoted (h : FamilyName s) : '"' ∉ s.toList :=
  h.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) (by decide) (by decide)

theorem FamilyName.line (h : FamilyName s) : '\n' ∉ s.toList :=
  h.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) (by decide) (by decide)

/-- A joined spelling decodes its family and leaves the member untouched. -/
theorem separate {family : String} (a b : String) (left : ':' ∉ a.toList) (right : ':' ∉ b.toList)
    (decoded : Vive.Source.labelPath a = family) (valid : Vive.Source.validMemberPath a) :
    Codes.parts? (a ++ "::" ++ b) = some (family,b) := by
  let s := a ++ "::" ++ b
  have win : Suffix s 0 (a.toList ++ ':'::':'::b.toList) := by
    have chars : s.toList = a.toList ++ ':'::':'::b.toList := by simp [s]
    rw [←chars]; exact Suffix.start _
  let i := 0 + width a.toList
  have stop : Vive.Text.scan s (· != ':') = i := win.scan_before left
  have root : s.extract 0 ⟨i⟩ = a := win.extract
  have lt : i < s.utf8ByteSize := win.advance.inside
  have sep : Suffix s (i+1) (':'::b.toList) := win.advance.tail
  have key : s.extract ⟨i+2⟩ s.endPos = b := sep.tail.extract_rest
  have no : Vive.Text.hasPair b ':' = false :=
    Bool.eq_false_iff.mpr fun hit => right (((Text.hasPair_iff ..).mp hit).subset (by simp))
  change Codes.parts? s = _
  have pair : Vive.Source.memberParts? s = some (a,b) := by
    rw [Vive.Source.memberParts?,Vive.Text.findPair,stop]
    simp [show ':'.utf8Size = 1 from rfl,sep.inside,Nat.ne_of_lt lt,sep.char,root,key,no]
  simp [Codes.parts?,pair,decoded,valid,guard]

theorem parts {family member : String} (a : FamilyName family) (b : ':' ∉ member.toList) :
    Codes.parts? (family ++ "::" ++ member) = some (Vive.Source.labelPath family,member) :=
  separate _ _ (a.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) (by decide) (by decide))
    b rfl ((familyName_iff _).mpr a)

theorem joined {family member : String} (a : FamilyName family) (b : Name member) :
    CodeLabel.joined? (family ++ "::" ++ member) codes = some ⟨Vive.Source.labelPath family,member,0,.ordinal⟩ := by
  have bare : '.' ∉ member.toList := b.excludes (by
    unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
    decide)
  simp [CodeLabel.joined?,parts a (plain b),Text.unqualified bare,literalLabel b,
    (memberName_iff _).mpr (.inl b),guard]

theorem quotedLabel {raw s : String} (h : Name s true) (chars : raw.toList = '`' :: (s.toList ++ ['`'])) :
    Vive.Source.labelName raw = s := by
  have valid := (name_iff _ true).mpr h
  obtain ⟨first,size,last,body⟩ := Text.delimiters chars
  change Vive.Identifier.inside raw = s at body
  simp [Vive.Source.labelName,Vive.Source.memberName,first,size,last,body,valid]

private theorem markFree (h : Name s true) (marks : c = ':' ∨ c = '.') :
    c ∉ s.toList := h.excludes (by
  rcases marks with rfl | rfl <;> unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial <;> decide)

/-- A row may carry both protected labels in one token. Its ordinal
    read has the same family and member as a separate selector. -/
theorem joinedProtected {f m front back : String} (family : Name f true) (member : Name m true)
    (root : front.toList = '`' :: (f.toList ++ ['`']))
    (key : back.toList = '`' :: (m.toList ++ ['`'])) :
    CodeLabel.joined? (front ++ "::" ++ back) codes = some ⟨f,m,0,.ordinal⟩ := by
  have tick : front.contains '`' := (Text.contains_iff ..).mpr (by rw [root]; simp)
  have one : front.splitOn "." = [front] := (Text.splitOn_one _ '.').mpr
    ⟨rfl,by rw [root]; simp [-String.toList,markFree family (.inr rfl)]⟩
  have no : '.' ∉ back.toList := by rw [key]; simp [-String.toList,markFree member (.inr rfl)]
  have both := separate (family := f) front back (by rw [root]; simp [-String.toList,markFree family (.inl rfl)])
    (by rw [key]; simp [-String.toList,markFree member (.inl rfl)])
  have valid : Vive.Source.validMemberPath front := by
    simp [Vive.Source.validMemberPath,tick,one,(memberName_iff front).mpr (.inr ⟨f,family,root⟩)]
  have parts : Codes.parts? (front ++ "::" ++ back) = some (f,back) := by
    have same : ".".intercalate [f] = f := rfl
    apply both _ valid
    simp [Vive.Source.labelPath,tick,one,quotedLabel family root,same]
  simp [CodeLabel.joined?,parts,Text.unqualified no,quotedLabel member key,(memberName_iff back).mpr (.inr ⟨m,member,key⟩),guard]

end ViveProofs.Codes
