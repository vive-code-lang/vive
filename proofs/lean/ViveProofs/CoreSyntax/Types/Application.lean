-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.Arguments
import ViveProofs.CoreSyntax.Header.Symbols

/-! Application spelling after removing exterior whitespace. The
    first opening delimiter separates the constructor from its
    arguments. The dotted slice shorthand supplies one argument. -/
namespace ViveProofs.CoreSyntax.Types
open Vive.Core (typeApplication TypeExpr)
open Header (Name Symbol)
open Grammar.Lexical (Initial Subsequent)
open Vive.SourceSlots (declaration)

def Constructor (chars : List Char) (name : String) :=
  '<' ∉ chars ∧ name = String.mk (Text.strip chars) ∧ Symbol name

def Plain (chars : List Char) := ¬∃ rest, chars = "slice.".toList ++ rest

inductive Head : List Char → String → List String → Prop where
  | slice : Head ("slice.".toList ++ tail) "slice" [String.mk tail]
  | atom (plain : Plain chars) (valid : Constructor chars n) : Head chars n []
  | app (plain : Plain (head ++ '<' :: (body ++ ['>']))) (valid : Constructor head n) (args : Arguments body xs) :
      Head (head ++ '<' :: (body ++ ['>'])) n xs

def Application (source : String) := Head (Text.strip source.toList)

theorem unspacedChar (h : Subsequent c true) : c.isWhitespace = false := by
  apply Bool.eq_false_iff.mpr
  intro space
  simp only [Char.isWhitespace,Bool.or_eq_true,decide_eq_true_eq] at space
  rcases space with (((rfl | rfl) | rfl) | rfl) <;> unfold Subsequent Initial at h <;> contradiction

theorem unspaced (h : Header.Name n) : ∀ c ∈ n.toList, c.isWhitespace = false := by
  intro c m
  apply unspacedChar
  exact Classical.byContradiction fun bad => h.excludes bad m

theorem strip_eq {xs : List Char} (h : ∀ c ∈ xs, c.isWhitespace = false) : Text.strip xs = xs := by
  have noDrop (xs : List Char) (ok : ∀ c ∈ xs, c.isWhitespace = false) : xs.dropWhile Char.isWhitespace = xs := by
    cases xs with
    | nil => rfl
    | cons c cs => simp [ok c List.mem_cons_self]
  have back : ∀ c ∈ xs.reverse, c.isWhitespace = false := by simpa using h
  rw [Text.strip,noDrop _ h,Text.dropEnd,noDrop _ back,List.reverse_reverse]

theorem strip_name (h : Header.Name s) : Text.strip s.toList = s.toList := strip_eq (unspaced h)

theorem symbol_unspaced (h : Symbol s) : ∀ c ∈ s.toList, c.isWhitespace = false := by
  rcases h with h | ⟨key,rfl,h⟩
  · exact unspaced h
  simpa [String.toList,String.data_append] using unspaced h

theorem symbol_atom (h : Symbol n) : Application n n [] := by
  unfold Application
  rw [strip_eq (symbol_unspaced h)]
  apply Head.atom
  · rintro ⟨xs,eq⟩
    have clean := h.excludes (c := '.') (by unfold Subsequent Initial; decide) (by decide)
    rw [eq] at clean
    exact clean (List.mem_append.mpr (.inl (by decide)))
  · exact ⟨h.excludes (by unfold Subsequent Initial; decide) (by decide),by rw [strip_eq (symbol_unspaced h)]; rfl,h⟩

theorem atom (h : Header.Name n) : Application n n [] := symbol_atom (.inl h)

private theorem partition (xs : List Char) : '<' ∉ xs ∨ ∃ left right, '<' ∉ left ∧ xs = left ++ '<' :: right := by
  induction xs with
  | nil => exact .inl (by simp)
  | cons c xs ih =>
    by_cases first : c = '<'
    · exact .inr ⟨[],xs,by simp,by simp [first]⟩
    rcases ih with h | ⟨l,r,clean,rfl⟩
    · exact .inl (by simp [Ne.symm first,h])
    · exact .inr ⟨c :: l,r,by simp [Ne.symm first,clean],rfl⟩

private theorem clear {xs : List Char} (clean : '<' ∉ xs) : ∀ c ∈ xs, (c != '<') = true := by
  intro c m
  simp only [bne_iff_ne]
  exact fun e => clean (e ▸ m)

theorem takeAtom (clean : '<' ∉ (s : String).toList) : s.takeWhile (· != '<') = s := by
  rw [Text.takeWhile]
  have h := List.takeWhile_append_of_pos (l₂ := []) (p := (· != '<')) (clear clean)
  simp only [List.append_nil,List.takeWhile_nil] at h
  exact congrArg String.mk h

theorem takeHead (spelling : (s : String).toList = head ++ '<' :: tail) (clean : '<' ∉ head) :
    s.takeWhile (· != '<') = String.mk head := by
  rw [Text.takeWhile,spelling,List.takeWhile_append_of_pos (clear clean)]
  simp

private theorem smaller (spelling : (s : String).toList = head ++ '<' :: tail) : String.mk head ≠ s := by
  intro eq
  have diff := congrArg List.length spelling
  rw [←eq] at diff
  simp at diff

private theorem back (spelling : (s : String).toList = before ++ [c]) : s.back = c := by
  have h : Text.Suffix s (Text.width before) [c] := ⟨before,String.ext spelling,rfl⟩
  change s.get (s.prev ⟨s.utf8ByteSize⟩) = _
  rw [h.size,Text.width_cons,Text.width_nil,Nat.add_zero,h.prev]
  exact h.char

private theorem closed (spelling : (s : String).toList = head ++ '<' :: tail) :
    (s.back == '>') ↔ ∃ body, tail = body ++ ['>'] := by
  rw [←List.getLast?_eq_some_iff]
  rcases List.eq_nil_or_concat tail with rfl | ⟨before,c,rfl⟩
  · simp [back spelling]
  · have end_ : s.toList = (head ++ '<' :: before) ++ [c] := by
      simpa [List.concat_eq_append] using spelling
    simp [back end_,List.concat_eq_append]

private theorem dropped (spelling : (s : String).toList = head ++ tail) :
    s.drop head.length = String.mk tail := by
  apply String.ext
  rw [Text.drop_eq]
  change s.toList.drop _ = tail
  rw [spelling,List.drop_left]

private theorem body_iff (spelling : (s : String).toList = head ++ '<' :: (body ++ ['>'])) :
    TypeExpr.arguments s ⟨(String.mk head).utf8ByteSize + 1⟩ ⟨s.utf8ByteSize - 1⟩ = .ok args ↔
      Arguments body args := by
  have tail : Text.Suffix s (Text.width head) ('<' :: (body ++ ['>'])) :=
    ⟨head, String.ext spelling, rfl⟩
  have part : Text.Suffix s (Text.width head + 1) (body ++ ['>']) := tail.tail
  change TypeExpr.arguments s ⟨Text.width head + 1⟩ _ = _ ↔ _
  rw [part.size,Text.width_append,show Text.width ['>'] = 1 by decide,← Nat.add_assoc,Nat.add_sub_cancel]
  exact arguments_span_iff part

private theorem name_iff {s : String} (clean : '<' ∉ s.toList) : declaration s.trim = .ok n ↔ Constructor s.toList n := by
  rw [Header.declaration_iff,Text.trim]
  simp only [Constructor,clean,not_false_eq_true,true_and]
  exact ⟨fun ⟨valid,rfl⟩ => ⟨rfl,valid⟩, fun ⟨rfl,valid⟩ => ⟨valid,rfl⟩⟩

private theorem not_slice {s : String} (h : Plain s.toList) : s.startsWith "slice." = false :=
  Bool.eq_false_iff.mpr (mt (Text.startsWith_iff ..).mp h)

private theorem slice_read (h : source.trim.toList = "slice.".toList ++ tail) :
    typeApplication.read source = .ok ("slice",[String.mk tail]) := by
  have hit := (Text.startsWith_iff source.trim "slice.").mpr ⟨_,h⟩
  have rest : source.trim.drop 6 = String.mk tail := dropped (s := source.trim) (head := "slice.".toList) h
  have prefix_ : Text.Suffix source.trim 0 ("slice.".toList ++ tail) := by
    rw [← h]; exact Text.Suffix.start _
  have first : source.trim.front = 's' := prefix_.char
  simp [typeApplication.read,first,hit,rest,pure,Except.pure]

private theorem atom_iff (h : Plain source.trim.toList) (clean : '<' ∉ source.trim.toList) :
    typeApplication.read source = .ok (name,args) ↔ Constructor source.trim.toList name ∧ args = [] := by
  simp [typeApplication.read,Text.before_eq,not_slice h,takeAtom clean,Header.bind_iff,name_iff clean,pure,Except.pure,←and_assoc]

private theorem app_iff (h : Plain source.trim.toList) (clean : '<' ∉ head)
    (spelling : source.trim.toList = head ++ '<' :: (body ++ ['>'])) :
    typeApplication.read source = .ok (name,args) ↔ Constructor head name ∧ Arguments body args := by
  have last := (closed spelling).mpr ⟨_,rfl⟩
  have id_ (n : String) : declaration (String.mk head).trim = .ok n ↔ Constructor head n :=
    name_iff (s := String.mk head) clean
  simp only [typeApplication.read,Text.before_eq,TypeExpr.applicationArgs,not_slice h,takeHead spelling clean,
    smaller spelling,last,beq_iff_eq,Bool.and_false,Bool.false_eq_true,if_false,if_true,pure_bind]
  simp [Header.bind_iff,id_,body_iff spelling,pure,Except.pure]

private theorem parsed_iff : typeApplication.read source = .ok (name,args) ↔ Application source name args := by
  have eq : Text.strip source.toList = source.trim.toList := by rw [Text.trim]; rfl
  rw [Application,eq]
  constructor
  · intro h
    by_cases plain : Plain source.trim.toList
    · rcases partition source.trim.toList with clean | ⟨head,tail,clean,spell⟩
      · obtain ⟨id_,rfl⟩ := (atom_iff plain clean).mp h
        exact .atom plain id_
      · have end_ : (source.trim.back == '>') := by
          apply Classical.byContradiction
          intro none
          simp [typeApplication.read,Text.before_eq,TypeExpr.applicationArgs,not_slice plain,takeHead spell clean,
            smaller spell,none,Header.bind_iff,throw] at h
        obtain ⟨body,rfl⟩ := (closed spell).mp end_
        obtain ⟨id_,list⟩ := (app_iff plain clean spell).mp h
        rw [spell] at plain ⊢
        exact .app plain id_ list
    · obtain ⟨tail,hits⟩ := Classical.byContradiction plain
      rw [slice_read hits] at h
      cases h
      rw [hits]
      exact .slice
  · intro h
    generalize src : source.trim.toList = chars at h
    cases h with
    | slice => exact slice_read src
    | atom plain id_ =>
      rw [←src] at plain id_
      exact (atom_iff plain id_.1).mpr ⟨id_,rfl⟩
    | app plain valid list =>
      rw [←src] at plain
      exact (app_iff plain valid.1 src).mpr ⟨valid,list⟩

/-- At a validated constructor boundary the general reader would extract
    exactly this prefix and pass the same two byte offsets to the scanner. -/
private theorem scanned (found : Vive.SourceSlots.symbolEnd? s = some i) (more : i ≠ s.utf8ByteSize)
    (delimited : (Vive.Text.scalarAt s i == '<' && s.back == '>') = true) :
    typeApplication.read s = (do
      return (s.extract 0 ⟨i⟩, ← TypeExpr.arguments s ⟨i+1⟩ ⟨s.utf8ByteSize-1⟩)) := by
  obtain ⟨head,tail,spell,rfl,valid⟩ := Header.symbol_prefix found
  have rest : Text.Suffix s (Text.width head) tail := ⟨head,String.ext spell,rfl⟩
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp delimited
  cases tail with
  | nil => exact (more rest.empty).elim
  | cons c tail =>
    rw [rest.scalarAt,beq_iff_eq] at first
    subst c
    obtain ⟨body,rfl⟩ := (closed spell).mp last
    have clean : '<' ∉ head := valid.excludes (by unfold Subsequent Initial; decide) (by decide)
    have plain : Plain s.toList := by
      rintro ⟨xs,dotted⟩
      have stem := takeHead spell clean
      rw [Text.takeWhile,dotted,List.takeWhile_append_of_pos (by decide)] at stem
      have ndot := valid.excludes (c := '.') (by unfold Subsequent Initial; decide) (by decide)
      rw [←stem] at ndot
      exact ndot (List.mem_append.mpr (.inl (by decide)))
    have trim : s.trim = s := by
      cases head with
      | nil =>
        rcases valid with empty | ⟨_,bad,_⟩
        · exact empty.elim
        · cases congrArg String.toList bad
      | cons c cs =>
        have initial : c.isWhitespace = false := symbol_unspaced valid c List.mem_cons_self
        rw [Text.trim]
        apply String.ext
        change Text.strip s.toList = s.toList
        rw [spell]
        simp [Text.strip,Text.dropEnd,initial,show '>'.isWhitespace = false from rfl]
    have start : Text.Suffix s 0 (head ++ '<' :: (body ++ ['>'])) := by
      rw [←spell]
      exact Text.Suffix.start s
    have extracted : s.extract 0 ⟨Text.width head⟩ = String.mk head := by simpa using start.extract
    have id_ : declaration (String.mk head).trim = .ok (String.mk head) :=
      (name_iff clean).mpr ⟨clean,by rw [strip_eq (symbol_unspaced valid)]; rfl,valid⟩
    simp only [typeApplication.read,trim,not_slice plain,Bool.and_false,Bool.false_eq_true,
      if_false,Text.before_eq,takeHead spell clean,id_,pure_bind,beq_iff_eq,smaller spell,
      TypeExpr.applicationArgs,last,if_true,extracted]
    rw [trim]
    rfl

theorem typeApplication_eq_read (source : String) : typeApplication source = typeApplication.read source := by
  unfold typeApplication
  cases found : Vive.SourceSlots.symbolEnd? source with
  | none => rfl
  | some i =>
    simp only []
    split
    · next full =>
      have valid : Vive.SourceSlots.symbol source := by simp [Vive.SourceSlots.symbol,found,full]
      rw [parsed_iff.mpr (symbol_atom (Header.symbol_iff.mp valid))]
    · next more =>
      split
      · next delimited => rw [scanned found (by simpa using more) delimited]
      · rfl

theorem typeApplication_iff : typeApplication source = .ok (name,args) ↔ Application source name args := by
  rw [typeApplication_eq_read,parsed_iff]

theorem Application.unique (h : Application s n xs) (other : Application s m ys) : n = m ∧ xs = ys :=
  Prod.mk.inj (Except.ok.inj ((typeApplication_iff.mpr h).symm.trans (typeApplication_iff.mpr other)))

theorem Head.name (h : Head xs n args) : Symbol n := by
  cases h with
  | slice => apply Or.inl; simp [Name,Grammar.Lexical.Name,Grammar.Lexical.Initial,Grammar.Lexical.Subsequent] <;> decide
  | atom _ valid | app _ valid _ => exact valid.2.2

theorem Head.bound (h : Head xs n args) (m : arg ∈ args) : arg.length < xs.length := by
  cases h with
  | @slice tail =>
    rcases List.mem_singleton.mp m with rfl
    change tail.length < ("slice.".toList ++ tail).length
    simp; omega
  | atom => simp at m
  | app _ _ list =>
    have val := list.bound m
    simp only [List.length_nil,List.length_append,List.length_cons] at val ⊢
    omega

theorem Application.smaller (h : Application src n args) (m : arg ∈ args) : arg.length < src.length :=
  Nat.lt_of_lt_of_le (Head.bound h m) (Text.strip_length _)

end ViveProofs.CoreSyntax.Types
