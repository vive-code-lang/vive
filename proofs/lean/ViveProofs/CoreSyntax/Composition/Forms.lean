-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.AssemblyText
import ViveProofs.CoreSyntax.Composition.Immediate
import ViveProofs.CoreSyntax.Composition.Assembly
import ViveProofs.CoreSyntax.Composition.Templates
import ViveProofs.CoreSyntax.Composition.Template.Assembly
import ViveProofs.CoreSyntax.Composition.Table
import ViveProofs.CoreSyntax.Composition.Procedure

/-! Standalone Core headers and blocks, and Surface declaration
    templates carrying physical rows. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Closed Rules)
open Ebnf (Reference)
open Vive.Core (TypeScope)

inductive Stage where | original | prepared

structure Context where
  types : TypeScope := {}
  stage : Stage := .original

/-- Expansion moves members to column zero and emits a scope delimiter.
    Restore one level of indentation to derive the entire declaration. -/
def scopedText (hd : String) (rest : List String) :=
  printRows (hd :: rest.dropLast.map ("  " ++ ·))

def Body (sg cg : Rules) (path hd : String) (rest : List String) : Stage → Prop
  | .original =>
    let normalized := assemblyRows rest (Vive.Surface.Frame.FamilyDirective.assembly hd.toSubstring)
    (normalized.Valid sg cg path ∧
      (Fragment sg cg path hd rest (fragmentRows hd rest normalized.rows) ∨ Static sg cg path hd rest)) ∨
      NamedAssembly.Scoped sg cg path true #[] (hd :: active true rest)
  | .prepared =>
    let normalized := assemblyRows rest
    ((words false hd).head? = some "namespace" ∧ rest.getLast? = some "end namespace" ∧
      Grammar.Sentence sg "logical-declaration" path (scopedText hd rest)) ∨
    (normalized.Valid sg cg path ∧ NamedAssembly.resolved #[] hd ∧ InstructionBlock sg cg path (CoreSections cg) hd normalized.rows)

def body (c : Closed sg) (r : Reference md) (path hd rest) (stage) :
    Decidable (Body sg r.rules path hd rest stage) :=
  match stage with
  | .prepared =>
    let normalized := assemblyRows rest
    letI := normalized.valid c r.rules path
    letI := instructionBlock c r path (CoreSections r.rules) hd normalized.rows
    letI := sentence c "logical-declaration" path (scopedText hd rest) .logical
    inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)))
  | .original =>
    let normalized := assemblyRows rest (Vive.Surface.Frame.FamilyDirective.assembly hd.toSubstring)
    letI := normalized.valid c r.rules path
    letI := fragment c r.rules path hd rest (fragmentRows hd rest normalized.rows)
    letI := static_ c r.rules path hd rest
    letI := NamedAssembly.scoped_ c r path true #[] (hd :: active true rest)
    inferInstanceAs (Decidable ((_ ∧ (_ ∨ _)) ∨ _))

/-- Derive the authored role header as Surface and each instruction
    through the closing row as Core. -/
def RoleBlock (sg cg : Rules) (path hd : String) (rest : List String) :=
  Grammar.Sentence sg "core-binding" path hd .mixed ∧ Ended false rest (procedureRows cg)

def roleBlock (c : Closed sg) (cg path hd rest) : Decidable (RoleBlock sg cg path hd rest) :=
  letI := sentence c "core-binding" path hd .mixed
  letI := ended false rest (procedureRows cg) (fun _ => inferInstanceAs (Decidable (Ebnf.StorageProc.Contents _ _)))
  inferInstanceAs (Decidable (_ ∧ _))

def Physical (sg cg : Rules) (ctx : Context) (path hd : String) (rest : List String) :=
  hd.trimLeft = hd ∧ ((rest = [] ∧ OneLine cg ctx.types path hd) ∨ FrameBlock cg (hd::rest) ∨
    TableBlock cg hd rest ∨ ProcedureBlock cg hd rest ∨ RoleBlock sg cg path hd rest ∨
    Body sg cg path hd rest ctx.stage)

def physical (c : Closed sg) (r : Reference md) (ctx : Context) (path hd rest) :
    Decidable (Physical sg r.rules ctx path hd rest) :=
  letI := oneLine r ctx.types path hd
  letI := roleBlock c r.rules path hd rest
  letI := body c r path hd rest ctx.stage
  inferInstanceAs (Decidable (_ ∧ ((_ ∧ _) ∨ _ ∨ _ ∨ _ ∨ _ ∨ _)))

end ViveProofs.CoreSyntax.Composition
