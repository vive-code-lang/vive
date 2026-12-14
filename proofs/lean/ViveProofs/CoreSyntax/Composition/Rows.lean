-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Group
import ViveProofs.Text.Join

/-! Individual rows retain their original text. A physical header is
    tokenized by the Core Unicode lexer. Inside assembly, a pipe row
    retains its payload as a single word. -/
namespace ViveProofs.CoreSyntax.Composition

def pipe (s : String) := s.toSubstring.trimLeft.front == '|'
def payload (s : String) := Vive.Source.AssemblyText.text (s.toSubstring.trimLeft.drop 1)

def words (asm : Bool) (s : String) :=
  if asm && pipe s then ["|",payload s] else Vive.Source.tokens s

def Wording (asm : Bool) (s : String) (ws : List String) :=
  if asm && pipe s then ws = ["|",payload s] else Unicode.Sentence s.toList ws

theorem wording_iff : words mode s = ws ↔ Wording mode s ws := by
  unfold words Wording
  split
  · exact eq_comm
  · exact Unicode.tokens_iff s

private theorem from_slice (s : String) : s.toSubstring.toString = s := by
  have src := Text.Suffix.start s
  have h : Text.Suffix s 0 (s.toList ++ []) := by simpa using src
  change s.extract ⟨0⟩ ⟨s.utf8ByteSize⟩ = _
  rw [src.size,h.extract]; rfl

theorem original_words (d : Vive.Source.Declaration) (asm : d.words.head? = some "asm") (s : String) :
    File.Words (some d) ⟨n,s.toSubstring⟩ (words true s) := by
  unfold File.Words File.ordinary
  by_cases h : pipe s = true
  · simp_all [pipe,words,payload]
  · simp_all [pipe,words,from_slice]; exact (Unicode.tokens_iff s).mp rfl

def locate (path : String) (ws : List String) : Vive.Core.Line := {location := path,content := .text ws}

def printRows := String.intercalate "\n"
def rows (text : String) := text.splitOn "\n"

theorem original_text (text : String) : printRows (rows text) = text := Text.split_join text '\n'

def active (asm : Bool) (xs : List String) := xs.filter fun s => !(words asm s).isEmpty

def Ended (asm : Bool) (src : List String) (body : List String → Prop)
    (closes : List String → Prop := (· = ["end"])) :=
  ∃ xs last, active asm src = xs ++ [last] ∧ closes (words asm last) ∧ body xs

def ended (asm src) (p : List String → Prop) (test_ : DecidablePred p)
    (closes : List String → Prop := (· = ["end"])) [DecidablePred closes] :
    Decidable (Ended asm src p closes) := by
  cases rev : (active asm src).reverse with
  | nil =>
    apply isFalse
    rintro ⟨_,_,h,_⟩
    simp [h] at rev
  | cons last rest =>
    letI := test_ rest.reverse
    refine decidable_of_iff (closes (words asm last) ∧ p rest.reverse) ?_
    exact ⟨fun h => ⟨rest.reverse,last,by simpa using congrArg List.reverse rev,h⟩,by
      rintro ⟨xs,z,e,ok,m⟩
      simp [e] at rev
      obtain ⟨rfl,rfl⟩ := rev
      simpa using And.intro ok m⟩

def Indented (xs : List String) := ∀ x ∈ xs, x.trimLeft ≠ x

instance : Decidable (Indented xs) := inferInstanceAs (Decidable (∀ x ∈ xs, x.trimLeft ≠ x))

end ViveProofs.CoreSyntax.Composition
