-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts.Groups
import Vive.Frontend.Layouts.Constraints
import Vive.Source.Targets
import Vive.Source.Signature.Labels

namespace Vive.Frontend.Layouts

open Source (Formal Signature)

def schema (origin : String) (prior : List FrameSyntax.Frame) (d : Source.Declaration) :
    Except String (List FrameSyntax.Frame) := do
  match d.words with
  | ["frame"] => d.header.problem "a frame needs a name and at least one field"
  | "frame" :: name :: fields =>
    let label := d.sourceName?.getD name
    if prior.any (fun f => f.key == name) then d.header.problem s!"duplicate frame '{label}'"
    if d.isPrivate then d.header.problem "a frame declares private fields through its layout"
    let f ← (FrameSyntax.declare origin label fields).mapError fun e => s!"{d.header.location}: {e}"
    let f ← d.body.foldlM (fun f line => (FrameSyntax.clause f line.words).mapError fun e => s!"{line.location}: {e}") f
    f.checkLayouts.mapError fun e => s!"{d.header.location}: {e}"
    return {f with key := name} :: prior
  | _ => return prior

/-- Resolve named layouts in their defining files, in declaration order. -/
def frames (modules : List Source.Module) : Except String (List FrameSyntax.Frame) := do
  let all ← modules.foldlM (fun seen m => m.declarations.foldlM (schema (m.file.getD "")) seen) []
  return all.reverse

/-- A role binding can share a cut with bare Core locals. Only the
    declared roles use protected operands. -/
def protectedRoles (slots : List (String × String)) := slots.filterMap fun (slot,label) =>
  if SourceSlots.protectedNames.lookup label == some slot then some label else none

def operand (roles : List String) (name : String) :=
  if roles.contains name then SourceSlots.operandName name else name

structure Scope where
  layouts : List FrameSyntax.Frame
  names : Std.HashMap String String := {}
  roles : List String := []

def Scope.place (s : Scope) (file? : Option String) :=
  if s.roles.isEmpty then physical file? else fun frame n => operand s.roles (physical file? frame n)

def bindArguments (frames : Scope) (file? : Option String) (args : List String) :=
  let place := frames.place file?
  args.flatMapM fun w => FrameSyntax.cutPart frames.layouts (Source.frameMarker frames.names w) place

def bindPrefix (frames : Scope) (file? : Option String) (operand : String → Bool)
    (words : List String) : Except String (List String) := do
  let (args, edges) := words.span operand
  return (← bindArguments frames file? args) ++ edges

/-- Only the operand cuts can include a frame reference. Preserve
    the target names, the dispatch tag and the continuation labels. -/
def bindInputs (frames : Scope) (file? : Option String) (op : String)
    (words : List String) : Except String (List String) := do
  let supplied := bindPrefix frames file? (fun w => !["->","else","?"].contains w)
  if Source.Call.direct op then
    let target :: args := words | return []
    return target :: (← supplied args)
  let untilArrow := bindPrefix frames file? (· != "->")
  match op, words with
  | "fork", left :: right :: "with" :: rest =>
    return left :: right :: "with" :: (← untilArrow rest)
  | "dispatch", tag :: "in" :: rest =>
    let (targets, suffix) := rest.span (· != "with")
    let "with" :: args := suffix | return words
    return tag :: "in" :: (targets ++ "with" :: (← untilArrow args))
  | "parallel", left :: rest =>
    let (inputs, suffix) := rest.span (· != "|")
    let "|" :: right :: args := suffix | return words
    return left :: ((← bindArguments frames file? inputs) ++ "|" :: right :: (← untilArrow args))
  | _, _ =>
    match Source.Targets.storageHandler? op with
    | none => return words
    | some handler =>
      let n := 3 + handler.extraBounds
      return words.take n ++ (← supplied (words.drop n))

def bindWords (frames : Scope) (file? : Option String) (words : List String) :
    Except String (List String) := do
  let op :: rest := words | return []
  return op :: (← bindInputs frames file? op rest)

def supplied? (frames : Scope) (file? : Option String) (label : Option String)
    (words : List String) : Except String (Option Source.SuppliedCall) := do
  let op :: target :: rest := words | return none
  let some mode := Source.CallMode.parse? op | return none
  let (args, suffix) := rest.span fun w => !["->","else","?"].contains w
  unless args.any ("%".isPrefixOf ·) do return none
  let marked := args.head? == some "with"
  let inputs ← bindArguments frames file? (if marked then args.drop 1 else args)
  return some ⟨label,mode,target,marked,inputs,suffix⟩

def bindingLines (frames : Scope) (file? : Option String)
    (line : Source.Line) : Except String Source.Line := do
  if let .invoke c := line.content then
    let operands ← c.binding.operands.mapM (bindArguments frames file?)
    return {line with content := .invoke {c with binding := {c.binding with operands}}}
  if let .supplied _ := line.content then return line
  let (label,words) := Source.statement line.words
  if let some call ← supplied? frames file? label words then return {line with content := .supplied call}
  let words ← bindWords frames file? words
  return {line with content := (label.map (· ++ ":")).toList ++ words}

def needsType (p : Source.Procedure) := p.frame.withTypes fun typeOf =>
  p.frame.entry.any fun
    | .slot f => (typeOf f).isNone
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

/-- Use the same physical slot facts for the body and the authored headers. -/
@[inline] def annotations (modules : List Source.Module) : List Source.Module → List Source.Module :=
  if modules.any (fun m => m.declarations.any (fun d => d.procedure.any needsType)) then
    List.map (annotated (collectFacts modules))
  else id

def infer (modules : List Source.Module) := annotations modules modules

def expandDeclaration (schemas : Scope) (file : String) (d : Source.Declaration) :
    Except String Source.Declaration := do
  let some p := d.procedure | return d
  let p := {p with frame := p.frame.bindFrames schemas.names}
  let (p,origin?) ← (groups schemas.layouts file p).mapError fun e => s!"{d.header.location}: {e}"
  let names := protectedRoles d.sourceSlots
  let marked := fun | Source.Field.slot f => names.contains f.name | _ => false
  let p := if origin?.isSome && !names.isEmpty && p.frame.entry.any marked then
    {p with frame := {p.frame.relabel (operand names) with logical := p.frame.logical}} else p
  let scope := {schemas with roles := names}
  return {d with procedure := some p,body := ← d.body.mapM (bindingLines scope origin?)}

def expandModule (schemas : List FrameSyntax.Frame) (m : Source.Module) : Except String Source.Module := do
  let scope := {layouts := schemas,names := .ofList m.frameNames : Scope}
  return {m with declarations := ← m.declarations.mapM (expandDeclaration scope (m.file.getD ""))}

/-- A frame reference requires resolution even in a program that
    declares zero frames. -/
def usesGroups (modules : List Source.Module) :=
  modules.any fun m => m.declarations.any fun d => d.procedure.any fun p => grouped p.frame

@[inline] def withLayouts (modules : List Source.Module) (finish : Bool → List Source.Module → α) : Except String α := do
  let schemas ← frames modules
  let expanded ← if schemas.isEmpty && !usesGroups modules then pure modules else modules.mapM (expandModule schemas)
  return finish (!schemas.isEmpty) expanded

def resolve (modules : List Source.Module) : Except String (List Source.Module) :=
  withLayouts modules fun _ expanded => infer expanded

end Vive.Frontend.Layouts
