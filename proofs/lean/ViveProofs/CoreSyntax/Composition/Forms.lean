-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.AssemblyText
import ViveProofs.CoreSyntax.Composition.Immediate
import ViveProofs.CoreSyntax.Composition.Assembly
import ViveProofs.CoreSyntax.Composition.Templates
import ViveProofs.CoreSyntax.Composition.Template.Assembly
import ViveProofs.CoreSyntax.Composition.Table
import ViveProofs.CoreSyntax.Composition.Procedure
import ViveProofs.CoreSyntax.Composition.SurfaceRegion.Block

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

structure InstructionRows where
  rows : List String
  selections : List (List String × List String) := []

/-- Use the block reader for the literal spelling of a physical member.
    An empty opener remains visible so the member grammar rejects it. -/
def assemblyRows (rows : List String) : InstructionRows := Id.run do
  unless rows.any (Vive.Source.AssemblyText.header ·.toSubstring) do return {rows}
  let text := String.intercalate "\n" rows
  let mut out := rows.toArray
  let mut selections := []
  for r in Vive.Source.Rows.all text do
    unless Vive.Source.AssemblyText.header out[r.number-1]!.toSubstring do continue
    let .ok roles := Vive.Source.AssemblyText.prepare r.slice | continue
    let (stop,body) := Vive.Source.AssemblyText.read roles text (Vive.Source.AssemblyText.width r.slice) none r.after #[]
    if body.isEmpty then continue
    let payload := out.extract r.number stop.number
    let staged := payload.any (fun s => Vive.Surface.Frame.FamilyDirective.control s.toSubstring.trimLeft)
    out := out.set! (r.number-1) ""
    for line in body do
      let raw := out[line.number-1]!
      -- An inner selector can bind marked operands. Check their concrete
      -- substitutions on the prepared stream after selection.
      if raw.trimLeft.front != '|' || (staged && raw.trimLeft.startsWith "|>") then
        let pad := raw.take (raw.length - raw.trimLeft.length)
        out := out.set! (line.number-1) (pad ++ "| " ++ line.words[1]!)
    if staged then
      selections := (payload.toList,(out.extract r.number stop.number).toList) :: selections
  return ⟨out.toList,selections⟩

/-- A fragment of literal instructions inherits the block and register
    roles of its caller. Only its original rows may use this reading.
    A fragment declaring its own assembly layout keeps that layout. -/
def fragmentRows (hd : String) (src normalized : List String) : List String :=
  if (words false hd).take 2 == ["asm","fragment"] && !src.any (fun s =>
      ["target","operand","clobber","instructions"].contains ((words true s).headD "")) then
    (assemblyRows ("instructions" :: src)).rows.tail
  else normalized

def Body (sg cg : Rules) (path hd : String) (rest : List String) (stage : Stage) : Prop :=
  let normalized := assemblyRows rest
  (∀ p ∈ normalized.selections, Staged.Payload sg cg path p.1 p.2) ∧
  match stage with
  | .original =>
    Fragment sg cg path hd rest (fragmentRows hd rest normalized.rows) ∨ Static sg cg path hd rest ∨
      NamedAssembly.Scoped sg cg path true #[] (hd :: active true normalized.rows)
  | .prepared => NamedAssembly.resolved #[] hd ∧ InstructionBlock sg cg path (CoreSections cg) hd normalized.rows

def body (c : Closed sg) (r : Reference md) (path hd rest) (stage) :
    Decidable (Body sg r.rules path hd rest stage) :=
  let normalized := assemblyRows rest
  letI : DecidablePred (fun p : List String × List String => Staged.Payload sg r.rules path p.1 p.2) :=
    fun p => Staged.payload c r.rules path p.1 p.2
  match stage with
  | .prepared =>
    letI := instructionBlock c r path (CoreSections r.rules) hd normalized.rows
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .original =>
    letI := fragment c r.rules path hd rest (fragmentRows hd rest normalized.rows)
    letI := static_ c r.rules path hd rest
    letI := NamedAssembly.scoped_ c r path true #[] (hd :: active true normalized.rows)
    inferInstanceAs (Decidable (_ ∧ (_ ∨ _ ∨ _)))

def Physical (sg cg : Rules) (ctx : Context) (path hd : String) (rest : List String) :=
  hd.trimLeft = hd ∧ ((rest = [] ∧ OneLine cg ctx.types path hd) ∨ FrameBlock cg (hd::rest) ∨
    TableBlock cg hd rest ∨ ProcedureBlock cg hd rest ∨
    SurfaceRegion.Block sg path hd rest ∨ Body sg cg path hd rest ctx.stage)

def physical (c : Closed sg) (r : Reference md) (ctx : Context) (path hd rest) :
    Decidable (Physical sg r.rules ctx path hd rest) :=
  letI := oneLine r ctx.types path hd
  letI := SurfaceRegion.block c path hd rest
  letI := body c r path hd rest ctx.stage
  inferInstanceAs (Decidable (_ ∧ ((_ ∧ _) ∨ _ ∨ _ ∨ _ ∨ _ ∨ _)))

end ViveProofs.CoreSyntax.Composition
