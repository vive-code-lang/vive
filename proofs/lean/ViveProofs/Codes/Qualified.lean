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
theorem plain (h : Name s) : ':' ∉ s.toList := h.excludes (by
  unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
  decide)

private theorem no_colon (h : Name s) : s.contains ':' = false := by
  cases hit : s.contains ':' with
  | false => rfl
  | true => exact (plain h ((Text.contains_iff ..).mp hit)).elim

theorem unjoinedLabel (h : Name s) : CodeLabel.joined? s codes = none := by
  have empty : Codes.parts? s = none := by simp [Codes.parts?,no_colon h,guard]
  rw [CodeLabel.joined?,empty]; rfl

/-- Linking can mark a family name without introducing a member separator. -/
theorem unjoinedSymbol (h : Name (Vive.SourceSlots.spelling s)) : CodeLabel.joined? s codes = none := by
  by_cases linked : Vive.SourceSlots.marked s
  · have free := plain h
    simp only [Vive.SourceSlots.spelling,linked,↓reduceIte] at free
    have no : ':' ∉ s.toList := by
      rw [(CoreSyntax.Header.marked s).mp linked]
      change ':' ∉ '#' :: '`' :: (s.drop 2).toList
      simp; exact free
    have absent : s.contains ':' = false := Bool.eq_false_iff.mpr (mt (Text.contains_iff ..).mp no)
    have empty : Codes.parts? s = none := by simp [Codes.parts?,absent,guard]
    rw [CodeLabel.joined?,empty]; rfl
  · exact unjoinedLabel (by simpa [Vive.SourceSlots.spelling,linked] using h)

theorem literalLabel (h : Name s hyphen) : labelName s = s := by
  have plain : s.front ≠ '`' := by
    intro eq
    have first := h.initial
    rw [eq] at first
    exact (by unfold Grammar.Lexical.Initial; decide : ¬ Grammar.Lexical.Initial '`') first
  simp [labelName,plain]

theorem symbolLabel (h : Name (Vive.SourceSlots.spelling s)) : labelName s = s := by
  by_cases linked : Vive.SourceSlots.marked s
  · have mark : s.front = '#' := beq_iff_eq.mp (Bool.and_eq_true_iff.mp linked).1
    simp [labelName,mark]
  · exact literalLabel (by simpa [Vive.SourceSlots.spelling,linked] using h : Name s)

def FamilyName (s : String) (hyphen := false) :=
  ∃ xs, Text.Delimited '.' s.toList xs ∧ ∀ x ∈ xs, Name x hyphen

theorem familyName_iff (s : String) (hyphen := false) : Codes.familyName s hyphen ↔ FamilyName s hyphen := by
  simp only [FamilyName,←Text.splitOn_iff,exists_eq_left']
  change Codes.familyName s hyphen ↔ ∀ x ∈ s.splitOn ".", Name x hyphen
  unfold Codes.familyName
  split
  · simp only [List.all_eq_true,name_iff]
  · rename_i h
    have one : s.splitOn "." = [s] := (Text.splitOn_one s '.').mpr ⟨rfl,mt (Text.contains_iff ..).mpr h⟩
    simp [one,name_iff]

theorem FamilyName.simple (h : Name s) : FamilyName s := by
  have plain : '.' ∉ s.toList := h.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
  exact ⟨[s],.last plain,by simpa⟩

theorem FamilyName.hyphen (h : FamilyName s allow) : FamilyName s true := by
  cases allow
  · obtain ⟨xs,path,names⟩ := h
    exact ⟨xs,path,fun x hx => Grammar.Lexer.name_hyphen (names x hx)⟩
  · exact h

private theorem excludes (xs : Text.Delimited '.' cs parts) (valid : ∀ x ∈ parts, Name x allow)
    (no : ¬Grammar.Lexical.Subsequent c allow) (dot : c ≠ '.') : c ∉ cs := by
  induction xs with
  | last _ => exact (valid _ (List.mem_cons_self ..)).excludes no
  | more _ _ ih =>
    have first := (valid _ (List.mem_cons_self ..)).excludes no
    have rest := ih (fun n m => valid n (List.mem_cons_of_mem _ m))
    simpa [dot] using And.intro first rest

theorem FamilyName.excludes (h : FamilyName s allow)
    (no : ¬Grammar.Lexical.Subsequent c allow) (dot : c ≠ '.') : c ∉ s.toList := by
  obtain ⟨_,xs,valid⟩ := h
  exact ViveProofs.Codes.excludes xs valid no dot

theorem FamilyName.plain (h : FamilyName s allow) : ':' ∉ s.toList :=
  h.hyphen.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) (by decide)

theorem FamilyName.labelPath (h : FamilyName s allow) : Vive.Source.labelPath s = s := by
  have bare : ¬s.contains '`' := by
    rw [Text.contains_iff]
    exact h.hyphen.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) (by decide)
  simp [Vive.Source.labelPath,bare]

theorem FamilyName.unquoted (h : FamilyName s) : '"' ∉ s.toList :=
  h.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) (by decide)

theorem FamilyName.line (h : FamilyName s allow) : '\n' ∉ s.toList :=
  h.hyphen.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) (by decide)

theorem FamilyName.first (h : FamilyName s) :
    ∃ c cs, s.toList = c::cs ∧ Grammar.Lexical.Initial c := by
  obtain ⟨_,xs,valid⟩ := h
  generalize s.toList = cs at *
  cases xs with
  | last _ =>
    have n := valid _ (List.mem_cons_self ..)
    cases cs with
    | nil => contradiction
    | cons c cs => exact ⟨c,cs,rfl,n.1⟩
  | @more left right _ _ _ =>
    have n := valid _ (List.mem_cons_self ..)
    cases left with
    | nil => contradiction
    | cons c cs => exact ⟨c,cs ++ '.'::right,rfl,n.1⟩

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

theorem parts {family member : String} (a : FamilyName family allow) (b : ':' ∉ member.toList) :
    Codes.parts? (family ++ "::" ++ member) = some (family,member) := by
  have colon : (family ++ "::" ++ member).contains ':' := (Text.contains_iff ..).mpr (by simp)
  simp [Codes.parts?,a.labelPath,colon,split _ _ a.plain b,(familyName_iff _ true).mpr a.hyphen,guard]

theorem joined {family member : String} (a : FamilyName family allow) (b : Name member) :
    CodeLabel.joined? (family ++ "::" ++ member) codes = some ⟨family,member,0,.ordinal⟩ := by
  have bare : '.' ∉ member.toList := b.excludes (by
    unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
    decide)
  simp [CodeLabel.joined?,parts a (plain b),Text.unqualified bare,literalLabel b,
    (name_iff _ true).mpr (Grammar.Lexer.name_hyphen b),guard]

theorem quotedLabel {raw s : String} (h : Name s true) (chars : raw.toList = '`' :: (s.toList ++ ['`'])) :
    Vive.Source.labelName raw = s := by
  have valid := (name_iff _ true).mpr h
  have start := Text.Suffix.start raw
  rw [chars] at start
  have first : raw.front = '`' := start.char
  have rest : (raw.drop 1).toList = s.toList ++ ['`'] := by
    have eq : (raw.drop 1).toList = raw.toList.drop 1 := Text.drop_eq _ _
    rw [eq,chars]
    rfl
  have tail : (raw.drop 1).endsWith "`" := (Text.endsWith_iff _ _).mpr ⟨_,rest⟩
  have body : (raw.drop 1).dropRight 1 = s := Text.dropRight_of_append rest
  simp [Vive.Source.labelName,Vive.Source.memberName,first,tail,body,valid]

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
  have colon : (front ++ "::" ++ back).contains ':' := (Text.contains_iff ..).mpr (by simp)
  have one : front.splitOn "." = [front] := (Text.splitOn_one _ '.').mpr
    ⟨rfl,by rw [root]; simp [-String.toList,markFree family (.inr rfl)]⟩
  have no : '.' ∉ back.toList := by rw [key]; simp [-String.toList,markFree member (.inr rfl)]
  have both := split front back (by rw [root]; simp [-String.toList,markFree family (.inl rfl)])
    (by rw [key]; simp [-String.toList,markFree member (.inl rfl)])
  have valid : Codes.familyName f true := (familyName_iff _ true).mpr
    ⟨[f],.last (markFree family (.inr rfl)),by simpa⟩
  have parts : Codes.parts? (front ++ "::" ++ back) = some (f,back) := by
    have same : ".".intercalate [f] = f := rfl
    simp [Codes.parts?,Vive.Source.labelPath,colon,both,tick,one,quotedLabel family root,same,valid,guard]
  simp [CodeLabel.joined?,parts,Text.unqualified no,quotedLabel member key,(name_iff _ true).mpr member,guard]

end ViveProofs.Codes
