-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Fields
import ViveProofs.Grammar.Identifier
import ViveProofs.Text.Prefix

/-! The syntactic heads selecting physical place declarations in a
    mixed token stream. Optional visibility precedes the head.
    A procedure name can be a value function when followed by '('.
    Record markers and field evidence resolve the scalar choice. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Token)
open Vive.Surface.Frame (headPosition placeDeclaration placeHead hasCoreField)

def keywordAt (ts : Array Token) (i : Nat) := if spelling ts i == "pub" then i+1 else i

def PhysicalProc (ts : Array Token) (i : Nat) :=
  spelling ts (keywordAt ts i) = "proc" ∧ spelling ts (keywordAt ts i + 1) ≠ "("

def NamedHeads := ["fn","signature","extern","host","struct","packed","variant","type","private","mobile","policy","interface","impl","dynamic"]
def RecordMarkers := ["<","anchored","paired","derive","align","repr","allocator","dispose"]

def RecordHead (ts : Array Token) (j : Nat) (scalar : Bool) (field : String → Prop) :=
  let t := spelling ts j
  let marker := spelling ts (j+2)
  (t = "record" ∨ t = "resource") ∧
    (marker ∈ RecordMarkers ∨ (marker = "{" ∧ (t = "resource" ∨ scalar = false ∨ Fields ts (j+3) field)))

def Place (ts : Array Token) (i : Nat) (scalar := true) (field := CoreType) :=
  let j := keywordAt ts i
  let head := spelling ts j
  let after := spelling ts (j+1)
  PhysicalProc ts i ∨ (head = "import" ∧ ∃ rest, after.toList = '"' :: rest) ∨
    (head = "impl" ∧ after = "<") ∨ (head = "signature" ∧ after = ":") ∨ (head ∈ NamedHeads ∧ Lexical.Name after false) ∨ RecordHead ts j scalar field

theorem head_eq (ts : Array Token) (i : Nat) : headPosition ts i = keywordAt ts i := by
  simp only [headPosition,keywordAt,spelling_bang]

private theorem quoted_path (name : String) : name.startsWith "\"" ↔ ∃ rest, name.toList = '"' :: rest :=
  Text.startsWith_iff name "\""

theorem placeHead_iff (ts : Array Token) (i : Nat) (scalar : Bool)
    {check : String → Bool} {field : String → Prop} (ok : ∀ n, check n ↔ field n) :
    placeHead ts i scalar true check ↔ Place ts i scalar field := by
  unfold placeHead Vive.Surface.Frame.placeKeywords Vive.Surface.Frame.Interface.keywords Vive.Surface.Frame.recordHead Place RecordHead PhysicalProc
  have look (j) : (ts[j]?.map (·.text)).getD "" = spelling ts j := rfl
  simp only [head_eq,←spelling_bang,look]
  generalize spelling ts (keywordAt ts i) = h
  by_cases p : h = "proc"
  · simp [p,NamedHeads]
  by_cases q : h = "import"
  · simp [q,NamedHeads,quoted_path]
  by_cases r : h = "record" ∨ h = "resource"
  · rcases r with same | same <;> simp [same,NamedHeads,RecordMarkers,fields_iff _ _ ok,or_assoc]
  · simp [p,q,r,NamedHeads,Lexical.name_iff,or_assoc]

theorem placeDeclaration_iff (ts : Array Token) (i : Nat) (scalar : Bool) :
    placeDeclaration ts i scalar ↔ Place ts i scalar :=
  placeHead_iff ts i scalar reserved_iff

end ViveProofs.Grammar.Lexer
