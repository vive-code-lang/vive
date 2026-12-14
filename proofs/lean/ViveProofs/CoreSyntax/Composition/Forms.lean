-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.AssemblyText
import ViveProofs.CoreSyntax.Composition.Grouping
import ViveProofs.CoreSyntax.Composition.Immediate
import ViveProofs.CoreSyntax.Composition.Assembly
import ViveProofs.CoreSyntax.Composition.Templates
import ViveProofs.CoreSyntax.Composition.Template.Assembly
import ViveProofs.CoreSyntax.Composition.Table
import ViveProofs.CoreSyntax.Composition.Procedure

/-! Standalone Core headers and blocks, and Surface declaration
    templates carrying physical rows. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Closed Rules Sentence)
open Ebnf (Reference)
open Vive.Core (TypeScope)

inductive Stage where | original | prepared deriving DecidableEq

structure Context where
  types : TypeScope := {}
  stage : Stage := .original
  origins : Option (Array Vive.Surface.Frame.RowOrigin) := none

def Context.privateSites (ctx : Context) :=
  if ctx.stage = .prepared then ctx.origins else none

def Context.profile (ctx : Context) := Grammar.Profile.logical none ctx.privateSites

def Body (sg cg : Rules) (path hd : String) (rest : List String) : Stage → Prop
  | .original =>
    let normalized := assemblyRows rest (Vive.Surface.Frame.FamilyDirective.assembly hd.toSubstring)
    Fragment sg cg path hd rest normalized ∨
      (normalized.Valid sg cg path ∧ Static sg cg path hd rest) ∨
      NamedAssembly.Scoped sg cg path true #[] (hd :: active true rest)
  | .prepared =>
    let normalized := assemblyRows rest
    normalized.Valid sg cg path ∧ NamedAssembly.resolved #[] hd ∧ InstructionBlock sg cg path (CoreSections cg) hd normalized.rows

def body (c : Closed sg) (r : Reference md) (path hd rest) (stage) :
    Decidable (Body sg r.rules path hd rest stage) :=
  match stage with
  | .prepared =>
    let normalized := assemblyRows rest
    letI := normalized.valid c r.rules path
    letI := instructionBlock c r path (CoreSections r.rules) hd normalized.rows
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .original =>
    let normalized := assemblyRows rest (Vive.Surface.Frame.FamilyDirective.assembly hd.toSubstring)
    letI := normalized.valid c r.rules path
    letI := fragment c r.rules path hd rest normalized
    letI := static_ c r.rules path hd rest
    letI := NamedAssembly.scoped_ c r path true #[] (hd :: active true rest)
    inferInstanceAs (Decidable (_ ∨ (_ ∧ _) ∨ _))

/-- Derive the authored role header as Surface and each instruction
    through the closing row as Core. -/
def bindingRule (hd : String) :=
  if (words false hd).head? == some "instantiate" then "family-instance" else "core-binding"

def RoleBlock (sg cg : Rules) (path hd : String) (rest : List String) :=
  Grammar.Sentence sg (bindingRule hd) path hd .mixed ∧ Ended false rest (procedureRows cg)

def roleBlock (c : Closed sg) (cg path hd rest) : Decidable (RoleBlock sg cg path hd rest) :=
  letI := sentence c (bindingRule hd) path hd .mixed
  letI := ended false rest (procedureRows cg) (fun _ => inferInstanceAs (Decidable (Ebnf.StorageProc.Contents _ _)))
  inferInstanceAs (Decidable (_ ∧ _))

def CoreRows (sg cg : Rules) (ctx : Context) (path : String) (q : Part) :=
  (q.tail = [] ∧ OneLine cg ctx.types path q.head) ∨ ProcedureBlock cg q.head q.tail ∨
    RoleBlock sg cg path q.head q.tail ∨ (classify q.head = .nominal ∧ TypeDeclaration sg path q.text)

def coreRows (c : Closed sg) (r : Reference md) (ctx : Context) (path q) :
    Decidable (CoreRows sg r.rules ctx path q) :=
  letI := oneLine r ctx.types path q.head
  letI := roleBlock c r.rules path q.head q.tail
  letI := typeDeclaration c path q.text
  inferInstanceAs (Decidable ((_ ∧ _) ∨ _ ∨ _ ∨ (_ ∧ _)))

/-- In an ordinary code family a member row must be indented past
    the header. Its distance from the margin is independent of the
    columns row and other members. -/
def catalogIndent (text : String) : String :=
  match text.data with
  | [] => text
  | c::xs => if c.isWhitespace then String.mk (c::xs.dropWhile Char.isWhitespace) else text

theorem catalogIndent_text (s : String) :
    (catalogIndent s).data.head? = s.data.head? ∧
    (catalogIndent s).data.dropWhile Char.isWhitespace = s.data.dropWhile Char.isWhitespace := by
  unfold catalogIndent
  split
  · exact ⟨rfl,rfl⟩
  · rename_i c tail eq
    by_cases h : c.isWhitespace
    · simp [eq,h]
      clear eq
      induction tail with
      | nil => rfl
      | cons x xs ih => by_cases k : x.isWhitespace <;> simp [k,ih]
    · simp [h]

def Catalog (sg : Rules) (path hd : String) (rest : List String) :=
  (kindWords hd).head? = some "codes" ∧
  Sentence sg "code-declaration" path (printRows (hd :: rest.map catalogIndent))

def catalog (c : Closed sg) (path hd rest) : Decidable (Catalog sg path hd rest) :=
  letI := sentence c "code-declaration" path (printRows (hd :: rest.map catalogIndent)) .logical
  inferInstanceAs (Decidable (_ ∧ _))

/-- Ordinary Core instructions group like their header. A declaration
    template or assembly block keeps the original body rows, including
    literal assembly punctuation. -/
def Block (sg cg : Rules) (ctx : Context) (path hd : String) (rest : List String) :=
  let p : Part := ⟨hd,rest⟩
  let n := p.continued
  hd.trimLeft = hd ∧ (FrameBlock cg (hd::rest) ∨ TableBlock cg hd rest ∨
    Catalog sg path hd rest ∨ p.WithDimensions sg path (CoreRows sg cg ctx path) ∨
    (Part.mk hd (rest.take n)).WithGroups fun q => Body sg cg path q.text (rest.drop n) ctx.stage)

def block (c : Closed sg) (r : Reference md) (ctx : Context) (path hd rest) :
    Decidable (Block sg r.rules ctx path hd rest) :=
  let p : Part := ⟨hd,rest⟩
  let n := p.continued
  letI := catalog c path hd rest
  letI := p.withDimensions c path _ (coreRows c r ctx path)
  letI := (Part.mk hd (rest.take n)).withGroups _ (fun q => body c r path q.text (rest.drop n) ctx.stage)
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _ ∨ _ ∨ _ ∨ _)))

end ViveProofs.CoreSyntax.Composition
