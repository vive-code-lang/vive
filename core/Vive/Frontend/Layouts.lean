-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.FrameSyntax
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

private def nameOf (field : FrameCalls.Slot) (visible : String) :=
  if visible.isEmpty then s!"(private field {field.name})" else field.name

def groups (frames : List FrameSyntax.Frame) (origin : String) (p : Source.Procedure) :
    Except String (Source.Procedure × List (String × String)) := do
  unless p.frame.entry.any (fun f => f matches .group _) ||
      (p.frame.ok.fields ++ p.frame.err.fields).any (·.startsWith "%") do return (p,[])
  let layout ← FrameSyntax.entry frames (p.frame.entry.map (·.entryToken))
  let symbol : FrameCalls.Proc := ⟨p.name,origin,false,layout.slots⟩
  let fields := layout.slots.zip (FrameSyntax.visible frames symbol)
  let names := fields.map fun (f,visible) => (f.name,nameOf f visible)
  let rename := fun token =>
    match token.splitOn ":" with
    | name :: rest => String.intercalate ":" ((names.lookup name |>.getD name) :: rest)
    | [] => token
  let mut entry : List Source.Field := []
  for field in p.frame.entry do
    match field with
    | .slot f => entry := entry ++ [.slot f]
    | .capability token => entry := entry ++ [.capability token]
    | .group token =>
      let members ← FrameSyntax.entry frames [token]
      for (member,state) in members.slots.zip members.tokens do
        let some (name,k) := member.brand | throw "missing layout field"
        let some group := frames.find? (·.name == name) | throw s!"unknown frame '{name}'"
        let some f := group.fields[k]? | throw "missing layout member"
        let kind := match f.kind with | .word => some "word" | .owner => some "owner" | .vacant => none
        let field : Formal := {
          name := (names.lookup f.name).getD f.name, type := kind
          live := state.contains ':', brand := some ⟨name,k,group.origin⟩ }
        entry := entry ++ [.slot field]
  let exit := fun (e : Source.Exit) => do
    let tokens ← e.fields.flatMapM fun token => do
      let ws ← FrameSyntax.exitTokens frames symbol [token]
      if token.startsWith "%" then return (ws.filter (·.contains ':')).map rename
      return ws.map rename
    return {e with fields := tokens}
  let expanded := entry.filterMap fun | .slot f => some f | _ => none
  let requiredReadOnly := p.frame.requiredReadOnly.map fun i =>
    match p.frame.formals[i]? with
    | none => expanded.length
    | some old => (expanded.findIdx? (·.name == old.name)).getD expanded.length
  return ({p with frame := {p.frame with entry,ok := ← exit p.frame.ok,err := ← exit p.frame.err,requiredReadOnly}}, names)

def bindArguments (frames : List FrameSyntax.Frame) (names : List (String × String)) (args : List String) :
    Except String (List String) := args.flatMapM fun token => do
  if token.startsWith "%" then
    return (← FrameSyntax.cutTokens frames [token]).map fun name => (names.lookup name).getD name
  return [token]

def bindWords (frames : List FrameSyntax.Frame) (names : List (String × String)) (words : List String) :
    Except String (List String) := do
  let op :: rest := words | return []
  if ["call","tail","fork","dispatch","taildispatch","parallel"].contains op then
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

def resolve (modules : List Source.Module) : Except String (List Source.Module) := do
  let schemas ← frames modules
  let expanded ← if schemas.isEmpty then pure modules else modules.mapM (expandModule schemas)
  return infer expanded

end Vive.Frontend.Layouts
