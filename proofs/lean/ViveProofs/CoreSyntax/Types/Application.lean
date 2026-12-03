-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.Arguments
import ViveProofs.CoreSyntax.Header.Names

/-! Application spelling after removing exterior whitespace. The
    first opening delimiter separates the constructor from its
    arguments. The dotted slice shorthand supplies one argument. -/
namespace ViveProofs.CoreSyntax.Types
open Vive.Core (typeApplication)
open Header (Name)
open Vive.SourceSlots (identifier)

def Constructor (chars : List Char) (name : String) :=
  '<' ∉ chars ∧ name = String.mk (Text.strip chars) ∧ Name name

def Plain (chars : List Char) := ¬∃ rest, chars = "slice.".toList ++ rest

inductive Head : List Char → String → List String → Prop where
  | slice : Head ("slice.".toList ++ tail) "slice" [String.mk tail]
  | atom (plain : Plain chars) (valid : Constructor chars n) : Head chars n []
  | app (plain : Plain (head ++ '<' :: (body ++ ['>']))) (valid : Constructor head n) (args : Arguments body xs) :
      Head (head ++ '<' :: (body ++ ['>'])) n xs

def Application (source : String) := Head (Text.strip source.toList)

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

private theorem takeAtom (clean : '<' ∉ (s : String).toList) : s.takeWhile (· != '<') = s := by
  rw [Text.takeWhile]
  have h := List.takeWhile_append_of_pos (l₂ := []) (p := (· != '<')) (clear clean)
  simp only [List.append_nil,List.takeWhile_nil] at h
  exact congrArg String.mk h

private theorem takeHead (spelling : (s : String).toList = head ++ '<' :: tail) (clean : '<' ∉ head) :
    s.takeWhile (· != '<') = String.mk head := by
  rw [Text.takeWhile,spelling,List.takeWhile_append_of_pos (clear clean)]
  simp

private theorem smaller (spelling : (s : String).toList = head ++ '<' :: tail) : String.mk head ≠ s := by
  intro eq
  have diff := congrArg List.length spelling
  rw [←eq] at diff
  simp at diff

private theorem closed (spelling : (s : String).toList = head ++ '<' :: tail) :
    s.endsWith ">" ↔ ∃ body, tail = body ++ ['>'] := by
  rw [Text.endsWith_iff]
  change (∃ before, s.toList = before ++ ['>']) ↔ _
  rw [←List.getLast?_eq_some_iff,←List.getLast?_eq_some_iff,spelling]
  rcases List.eq_nil_or_concat tail with rfl | ⟨before,c,rfl⟩
  · simp
  · rw [List.concat_eq_append,←List.cons_append,←List.append_assoc]
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or]

private theorem dropped (spelling : (s : String).toList = head ++ tail) :
    s.drop head.length = String.mk tail := by
  apply String.ext
  rw [Text.drop_eq]
  change s.toList.drop _ = tail
  rw [spelling,List.drop_left]

private theorem extract_body (spelling : (s : String).toList = head ++ '<' :: (body ++ ['>'])) :
    ((s.drop ((String.mk head).length + 1)).dropRight 1) = String.mk body := by
  have pre : s.toList = (head ++ ['<']) ++ (body ++ ['>']) := by simpa using spelling
  have h := dropped pre
  simp only [List.length_append,List.length_singleton] at h
  change (s.drop (head.length + 1)).dropRight 1 = _
  rw [h]
  exact Text.dropRight_of_append (after := ['>']) rfl

private theorem name_iff {s : String} (clean : '<' ∉ s.toList) : identifier s.trim = .ok n ↔ Constructor s.toList n := by
  rw [Header.identifier_iff,Text.trim]
  simp only [Constructor,clean,not_false_eq_true,true_and]
  exact ⟨fun ⟨valid,rfl⟩ => ⟨rfl,valid⟩, fun ⟨rfl,valid⟩ => ⟨valid,rfl⟩⟩

private theorem not_slice {s : String} (h : Plain s.toList) : s.startsWith "slice." = false :=
  Bool.eq_false_iff.mpr (mt (Text.startsWith_iff ..).mp h)

private theorem slice_read (h : source.trim.toList = "slice.".toList ++ tail) :
    typeApplication source = .ok ("slice",[String.mk tail]) := by
  have hit := (Text.startsWith_iff source.trim "slice.").mpr ⟨_,h⟩
  have rest : source.trim.drop 6 = String.mk tail := dropped (s := source.trim) (head := "slice.".toList) h
  simp [typeApplication,hit,rest,pure,Except.pure]

private theorem atom_iff (h : Plain source.trim.toList) (clean : '<' ∉ source.trim.toList) :
    typeApplication source = .ok (name,args) ↔ Constructor source.trim.toList name ∧ args = [] := by
  simp [typeApplication,not_slice h,takeAtom clean,Header.bind_iff,name_iff clean,pure,Except.pure,←and_assoc]

private theorem app_iff (h : Plain source.trim.toList) (clean : '<' ∉ head)
    (spelling : source.trim.toList = head ++ '<' :: (body ++ ['>'])) :
    typeApplication source = .ok (name,args) ↔ Constructor head name ∧ Arguments body args := by
  have last := (closed spelling).mpr ⟨_,rfl⟩
  have id_ (n : String) : identifier (String.mk head).trim = .ok n ↔ Constructor head n :=
    name_iff (s := String.mk head) clean
  simp only [typeApplication,not_slice h,takeHead spelling clean,smaller spelling,last,extract_body spelling,beq_iff_eq,
    Bool.false_eq_true,if_false,if_true,pure_bind]
  simp [
    Header.bind_iff,id_,arguments_iff,pure,Except.pure]

theorem typeApplication_iff : typeApplication source = .ok (name,args) ↔ Application source name args := by
  have eq : Text.strip source.toList = source.trim.toList := by rw [Text.trim]; rfl
  rw [Application,eq]
  constructor
  · intro h
    by_cases plain : Plain source.trim.toList
    · rcases partition source.trim.toList with clean | ⟨head,tail,clean,spell⟩
      · obtain ⟨id_,rfl⟩ := (atom_iff plain clean).mp h
        exact .atom plain id_
      · have end_ : source.trim.endsWith ">" := by
          apply Classical.byContradiction
          intro none
          simp [typeApplication,not_slice plain,takeHead spell clean,smaller spell,none,Header.bind_iff,throw] at h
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

theorem Application.unique (h : Application s n xs) (other : Application s m ys) : n = m ∧ xs = ys :=
  Prod.mk.inj (Except.ok.inj ((typeApplication_iff.mpr h).symm.trans (typeApplication_iff.mpr other)))

theorem Head.name (h : Head xs n args) : Name n := by
  cases h with
  | slice => simp [Name,Grammar.Lexical.Name,Grammar.Lexical.Initial,Grammar.Lexical.Subsequent] <;> decide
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
