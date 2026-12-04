-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts.Groups
import Vive.Frontend.Layouts.Constraints
import Vive.Source.Module

namespace Vive.Frontend.Layouts

open Source (Formal Signature)

def schema (origin : String) (prior : List FrameSyntax.Frame) (d : Source.Declaration) :
    Except String (List FrameSyntax.Frame) := do
  match d.words with
  | ["frame"] => d.header.problem "a frame needs a name and at least one field"
  | "frame" :: name :: fields =>
    if prior.any (fun f => f.name == name) then d.header.problem s!"duplicate frame '{name}'"
    if d.isPrivate then d.header.problem "a frame declares private fields through its layout"
    let f ← (FrameSyntax.declare origin name fields).mapError fun e => s!"{d.header.location}: {e}"
    let f ← d.body.foldlM (fun f line => (FrameSyntax.clause f line.words).mapError fun e => s!"{line.location}: {e}") f
    f.checkLayouts
    return f :: prior
  | _ => return prior

/-- Resolve named layouts in their defining files, in declaration order. -/
def frames (modules : List Source.Module) : Except String (List FrameSyntax.Frame) := do
  let all ← modules.foldlM (fun seen m => m.declarations.foldlM (schema (m.file.getD "")) seen) []
  return all.reverse

def bindArguments (frames : List FrameSyntax.Frame) (names : List (String × String)) (args : List String) :
    Except String (List String) := args.flatMapM fun token => do
  if token.startsWith "%" then
    return (← FrameSyntax.cutTokens frames [token]).map fun name => (names.lookup name).getD name
  return [token]

def bindWords (frames : List FrameSyntax.Frame) (names : List (String × String)) (words : List String) :
    Except String (List String) := do
  let op :: rest := words | return []
  if Vive.Source.Call.direct op || ["fork","dispatch","taildispatch","parallel"].contains op then
    return op :: (← bindArguments frames names rest)
  return words

def bindingLines (frames : List FrameSyntax.Frame) (names : List (String × String))
    (line : Source.Line) : Except String Source.Line := do
  if let .invoke c := line.content then
    let operands ← c.binding.operands.mapM (bindArguments frames names)
    return {line with content := .invoke {c with binding := {c.binding with operands}}}
  let (label,words) := Source.statement line.words
  let words ← bindWords frames names words
  return {line with content := (label.map (· ++ ":")).toList ++ words}

def needsType (p : Source.Procedure) := p.frame.entry.any fun
  | .slot f => f.type.isNone && (p.frame.resultType f.name).isNone
  | _ => false

def annotateField (facts : Facts) (site : Site) : Source.Field → Source.Field
  | .slot f => .slot {f with type := f.type.orElse (fun _ => facts[(site,f.name)]?)}
  | group => group

def annotate (facts : Facts) (path : String) (d : Source.Declaration) : Source.Declaration :=
  match d.procedure with
  | none => d
  | some p =>
    let site := siteOf path p.name
    let entry := p.frame.entry.map (annotateField facts site)
    {d with procedure := some {p with frame := {p.frame with entry}}}

def annotated (facts : Facts) (m : Source.Module) : Source.Module :=
  {m with declarations := m.declarations.map (annotate facts (m.file.getD ""))}

def infer (modules : List Source.Module) : List Source.Module :=
  if modules.any (fun m => m.declarations.any (fun d => d.procedure.any needsType)) then
    modules.map (annotated (collectFacts modules))
  else modules

def expandDeclaration (schemas : List FrameSyntax.Frame) (file : String) (d : Source.Declaration) :
    Except String Source.Declaration := do
  let some p := d.procedure | return d
  let (p,names) ← (groups schemas file p).mapError fun e => s!"{d.header.location}: {e}"
  return {d with procedure := some p,body := ← d.body.mapM (bindingLines schemas names)}

def expandModule (schemas : List FrameSyntax.Frame) (m : Source.Module) : Except String Source.Module := do
  return {m with declarations := ← m.declarations.mapM (expandDeclaration schemas (m.file.getD ""))}

/-- A frame reference requires resolution even in a program that
    declares zero frames. -/
def usesGroups (modules : List Source.Module) :=
  modules.any fun m => m.declarations.any fun d => d.procedure.any fun p => grouped p.frame

def resolve (modules : List Source.Module) : Except String (List Source.Module) := do
  let schemas ← frames modules
  let expanded ← if schemas.isEmpty && !usesGroups modules then pure modules else modules.mapM (expandModule schemas)
  return infer expanded

end Vive.Frontend.Layouts
