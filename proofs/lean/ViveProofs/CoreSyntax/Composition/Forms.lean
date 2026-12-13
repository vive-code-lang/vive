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

inductive Stage where | original | prepared deriving DecidableEq

structure Context where
  types : TypeScope := {}
  stage : Stage := .original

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

def Block (sg cg : Rules) (ctx : Context) (path hd : String) (rest : List String) :=
  let p := Part.heading ⟨hd,rest⟩
  hd.trimLeft = hd ∧ ((rest = [] ∧ OneLine cg ctx.types path hd) ∨ FrameBlock cg (hd::rest) ∨
    TableBlock cg hd rest ∨ ProcedureBlock cg hd rest ∨ RoleBlock sg cg path hd rest ∨
    Body sg cg path p.head p.tail ctx.stage)

def block (c : Closed sg) (r : Reference md) (ctx : Context) (path hd rest) :
    Decidable (Block sg r.rules ctx path hd rest) :=
  letI := oneLine r ctx.types path hd
  letI := roleBlock c r.rules path hd rest
  let p := Part.heading ⟨hd,rest⟩
  letI := body c r path p.head p.tail ctx.stage
  inferInstanceAs (Decidable (_ ∧ ((_ ∧ _) ∨ _ ∨ _ ∨ _ ∨ _ ∨ _)))

end ViveProofs.CoreSyntax.Composition
