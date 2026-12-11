-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FileNames
import ViveProofs.CoreSyntax.Comments.Region
import ViveProofs.CoreSyntax.Header.Names
import ViveProofs.Text.Split
import ViveProofs.Text.Suffix
import ViveProofs.Text.StripPrefix

/-! A physical file import names a path with a slash or the .vive
    suffix, or selects a module with an optional alias. The path, alias and
    original source line are carried into the dependency list. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Source (FileImport lineTokens)
open Vive.Std (Library)
open Header (Name)
open Vive.Source.Rows (Row)
open Unicode (Sentence)
open Text (Suffix window width)
open File (Authored)

def Path (name : String) := (∃ stem, name.toList = stem ++ ".vive".toList) ∨ '/' ∈ name.toList

theorem path_iff (name : String) : (name.endsWith ".vive" || name.contains '/') ↔ Path name := by
  simp only [Bool.or_eq_true,Text.endsWith_iff,Text.contains_iff,Path]

def Dotted (w : String) := ∃ parts, Text.Delimited '.' w.toList parts ∧ ∀ n ∈ parts, Name n

theorem dotted_iff : (w.splitOn ".").all (Vive.Identifier.valid · true) ↔ Dotted w := by
  have split_ (ps) : w.splitOn "." = ps ↔ Text.Delimited '.' w.toList ps := Text.splitOn_iff w '.'
  simp only [Dotted,←split_]
  simp [Name,Grammar.Lexical.name_iff]

theorem Dotted.last (d : Dotted name) : Name (name.splitOn ".").getLast! := by
  obtain ⟨parts,split,names⟩ := d
  have eq : name.splitOn "." = parts := (Text.splitOn_iff name '.').mpr split
  rw [eq]
  apply names
  have ne := split.nonempty
  cases parts with
  | nil => contradiction
  | cons a as => simp [List.getLast!]

theorem reserved_iff : Library.all.any (·.name == n) ↔ ∃ l : Library, n = l.name := by
  simp only [List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨l,_,eq⟩; exact ⟨l,eq.symm⟩
  · rintro ⟨l,rfl⟩; exact ⟨l,by cases l <;> simp [Library.all],rfl⟩

def Named (n : String) := ¬Path n ∧ (¬∃ l : Library, n = l.name) ∧ Dotted n

private theorem named_iff (hp : ¬FileImport.isPath n) :
    (!Library.all.any (·.name == n) && (n.splitOn ".").all (Vive.Identifier.valid · true)) ↔ Named n := by
  have path : ¬Path n := fun p => hp ((path_iff _).mpr p)
  simp only [Named,path,not_false_eq_true,true_and,Bool.and_eq_true,dotted_iff,←reserved_iff]
  simp

inductive Form (line : Nat) : List String → FileImport → Prop where
  | aliased : Form line ["import",name,"as",alias] ⟨name,some alias,line,.plain⟩
  | named (valid : Named name) : Form line ["import",name] ⟨name,some (name.splitOn ".").getLast!,line,.plain⟩
  | direct (path : Path name) : Form line ["import",name] ⟨name,none,line,.plain⟩

theorem form_iff (line : Nat) : FileImport.parse? line ws = some dep ↔ Form line ws dep := by
  constructor
  · intro hit
    unfold FileImport.parse? at hit
    split at hit
    · cases hit; exact .aliased
    · split at hit
      · rename_i p
        cases hit
        exact .direct ((path_iff _).mp p)
      · rename_i noPath
        dsimp only at hit
        split at hit
        · rename_i named
          cases hit
          exact .named ((named_iff noPath).mp named)
        · cases hit
    · cases hit
  · intro h
    cases h with
    | aliased => rfl
    | named valid =>
      have noPath : ¬FileImport.isPath _ := fun p => valid.1 ((path_iff _).mp p)
      simp [FileImport.parse?,noPath,(named_iff noPath).mpr valid]
    | direct p => simp [FileImport.parse?,FileImport.isPath,(path_iff _).mpr p]

theorem Form.number (h : Form n ws dep) : dep.line = n := by cases h <;> rfl

/-- The line grammar preserves quote delimiters. Decode path positions before
    testing the import form, retaining the original words as lexical evidence. -/
def Decoded (raw : List String) (shape : List String → Prop) :=
  ∃ words, Vive.Source.PathLiteral.read raw = .ok words ∧ shape words

open Vive.Source.PathLiteral in
private theorem operands_plain {names : List String} (h : ∀ w ∈ names, ¬w.startsWith "\"") :
    names.mapM (operand true) = .ok names := by
  induction names with
  | nil => rfl
  | cons name names ih =>
    simp only [List.forall_mem_cons] at h
    simp [List.mapM_cons,operand,h.1,ih h.2,bind,Except.bind,pure,Except.pure]

open Vive.Source.PathLiteral in
/-- Without a quoted path, the original token grammar applies unchanged. -/
theorem read_plain {raw : List String} (h : ∀ w ∈ raw, ¬w.startsWith "\"") : read raw = .ok raw := by
  unfold Vive.Source.PathLiteral.read
  split
  · simp only [List.forall_mem_cons] at h
    rw [read_plain h.2]; rfl
  · simp only [List.forall_mem_cons] at h
    simp [operand,h.2.1,pure,Except.pure]; rfl
  · simp only [List.forall_mem_cons] at h
    rw [operands_plain h.2]; rfl
  · simp only [List.forall_mem_cons] at h
    rw [operands_plain h.2]; rfl
  · rfl
termination_by raw.length

private theorem mapped {f : α → List String} {result : Except String α}
    (ok : f <$> result = .ok words) : ∃ a, f a = words := by
  cases result with
  | error _ => cases ok
  | ok a => exact ⟨a,Except.ok.inj ok⟩

theorem decoded_head (ok : Vive.Source.PathLiteral.read raw = .ok words) :
    raw.head? = words.head? := by
  unfold Vive.Source.PathLiteral.read at ok
  split at ok
  · obtain ⟨_,rfl⟩ := mapped ok; rfl
  · obtain ⟨_,rfl⟩ := mapped ok; rfl
  · obtain ⟨_,rfl⟩ := mapped ok; rfl
  · obtain ⟨_,rfl⟩ := mapped ok; rfl
  · cases ok; rfl

def Written (text : String) (r : Row) (dep : FileImport) :=
  ¬Comments.Masked text r.number ∧ ∃ ws, Sentence r.slice.toString.toList ws ∧
    Decoded ws (fun words => Form r.number words dep)

theorem Written.number (h : Written text r dep) : dep.line = r.number := by
  obtain ⟨_,_,_,_,_,form⟩ := h
  exact form.number

private theorem spelling (lex : Sentence src ws) (hit : ws.head? = some "import") :
    ∃ tail, src.dropWhile Char.isWhitespace = "import".toList ++ tail := by
  induction lex with
  | eof | comment | left | right => simp at hit
  | @gap c _ _ sp _ ih =>
    have yes : Char.isWhitespace c := by simpa [Char.isWhitespace,Unicode.Whitespace,or_assoc] using sp
    rw [List.dropWhile_cons_of_pos yes]
    exact ih hit
  | word w _ =>
    have eq := congrArg String.toList (Option.some.inj hit)
    change _ :: _ = "import".toList at eq
    rw [w.split,eq]
    exact ⟨_,rfl⟩

private theorem prefixed (pos : Suffix text i (xs ++ rest))
    (word : ∃ tail, xs.dropWhile Char.isWhitespace = "import".toList ++ tail) :
    ((window text i xs).trimLeft.dropPrefix? "import".toSubstring).isSome := by
  rw [pos.trimLeft_window]
  obtain ⟨tail,e⟩ := word
  have at_ := pos.afterWhile Char.isWhitespace
  have hit := (at_.dropPrefix_window "import").mpr ⟨tail,e,rfl⟩
  rw [hit]
  rfl

theorem Written.prefix (h : Written text r dep) (a : Authored text r) :
    (r.slice.trimLeft.dropPrefix? "import".toSubstring).isSome := by
  obtain ⟨rest,at_⟩ := a.spelling
  have eq : window text r.slice.startPos.byteIdx r.slice.toString.toList = r.slice := by
    unfold window
    have end_ : r.slice.stopPos.byteIdx = r.slice.startPos.byteIdx + width r.slice.toString.toList := a.width
    rw [←end_,←a.source]
  obtain ⟨_,ws,lex,_,read,form⟩ := h
  have first : ws.head? = some "import" := by rw [decoded_head read]; cases form <;> rfl
  have ok := prefixed at_ (spelling lex first)
  rwa [eq] at ok

end ViveProofs.CoreSyntax.Import
