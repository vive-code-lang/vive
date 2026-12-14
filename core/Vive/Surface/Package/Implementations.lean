-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files
import Vive.Source.Rows.Indented
import Vive.Source.Rows.Tokens
import Vive.Source.Signature.Labels
import Vive.Frontend.Header
import Vive.Surface.Syntax.Lists

/-! Bind implementations to ordinary function headers before reading their
    bodies. Only the body's local slot names can differ from the declaration. -/
namespace Vive.Surface.Package

open Frame.Logical (Header)

private abbrev Result := Except String

structure Claim where
  name : String
  actuals : List String
  trailing : Nat := 0
  raw : Bool := false
  expression : Array Token := #[]

def Claim.read (file : String) (row : Source.Rows.Row) : Result Claim := do
  if let "implements" :: name :: "in" :: actuals := Source.lineTokens row.slice then
    return {name := Source.labelName name,actuals,raw := true}
  let (tokens,after_) ← Source.Rows.tokens file row
  let parse : Parse Claim := do
    expect "implements"
    let name ← reference
    let params ← Parser.namesInParens
    return {name := name.text,actuals := params.toList.map (·.text)
            trailing := after_.number-row.number,expression := ← Frame.Logical.expressionTail}
  return (← parse.finish {path := file,tokens}).1

def Claim.bind (claim : Claim) (decl : Header) (file : String) (line : Nat) : Result Header := do
  let actuals := claim.actuals
  let proc := decl.declaration.procedure.get!
  let args := proc.frame.formals.filter fun f => claim.raw || f.live
  unless args.length == actuals.length do
    throw s!"expected {args.length} implementation parameters"
  let mut names : Std.HashMap String String := {}
  for (f,n) in args.zip actuals do
    let (name,vacant) ← SourceSlots.storageSlotName n
    if vacant == f.live then throw s!"expected {if f.live then "a live" else "a vacant (?)"} parameter for '{f.name}'"
    names := names.insert f.name name
  let rename := fun n => names.getD n n
  let frame := proc.frame.relabel rename
  Identifier.distinct "implementation place" (frame.formals.map (·.name))
  let parameter := fun (p : Frame.Logical.Parameter) =>
    let name := rename p.name
    {p with name, ty := Frame.mapAnchors p.ty rename, inputPath := []
            opening? := p.opening?.map fun b => {b with target.text := name}}
  let original := decl.declaration
  let row := if original.isPrivate then original.words else original.header.words
  let slots := args.filterMap fun f => if rename f.name == f.name then none else some (rename f.name,f.name)
  let declaration : Source.Declaration := {
    header := ⟨line,row,file,1⟩, procedure := some {proc with frame}, sourceSlots := slots
    wordArithmetic := if claim.raw then none else some (original.wordArithmetic.getD decl.arithmetic)}
  return {decl with
    trailing := claim.trailing, instructions := claim.raw, declaration
    inputs := decl.inputs.map parameter, outputs := decl.outputs.map parameter
    failure := decl.failure.map rename, inputGroups := {}, expression := claim.expression}

abbrev SharedHeaders := Std.HashMap String Header

/-- Resolve roots before an implementation can introduce a local name
    that captures an undeclared lender. -/
private def checkLenders (frame : Source.Signature) : Result Unit := do
  let formals := frame.formals
  let names := Thunk.mk fun _ => Std.HashSet.ofList (formals.map (·.name))
  for f in formals do
    let some ty := f.type | continue
    unless ty.contains '@' do continue
    let (_,some origin) ← Frontend.Header.annotation f.name ty | continue
    for root in origin.roots do
      unless names.get.contains root do throw s!"unknown borrow source '{root}'"

/-- Keep type declarations in the source unit, but suppress body lowering
    for each function whose implementation is supplied in another file. -/
def declarations (file src : String) (prepared : Source.FrameSource) : Result (SharedHeaders × Source.FrameSource) := do
  let text := (prepared.expansion.map (·.source)).getD src
  let mut contracts := {}
  let mut interfaces := prepared.interfaces
  for row in Source.Rows.all text do
    let some h := prepared.headers[row.number]? | continue
    let some proc := h.declaration.procedure | continue
    let n := Source.Targets.name proc.name
    if contracts.contains n then throw s!"{file}:{row.number}: duplicate shared declaration '{n}'"
    let last := row.through h.trailing
    let body := (Source.Rows.indented last).1
    let empty ← if body.trim.isEmpty then pure true else
      (lex file body (last.number+1)).map fun ts => ts[0]?.any (·.text == "<eof>")
    unless h.declaration.words.head? == some "proc" && proc.frame.logical.isSome && h.expression.isEmpty && empty do
      throw s!"{file}:{row.number}: a shared function declares its signature without a body"
    (checkLenders proc.frame).mapError fun reason => s!"{file}:{row.number}: {reason}"
    contracts := contracts.insert n h
    interfaces := interfaces.insert row.number (last.number,⟨last.after.byte⟩,#[])
  return (contracts,{prepared with interfaces})

abbrev ClaimState := SharedHeaders × Source.Bodies.Headers × List String

/-- Only a pending declaration can supply a body header. -/
def install (file : String) (state : ClaimState) (row : Source.Rows.Row) : Result ClaimState := do
  let (remaining,headers,claimed) := state
  let locate := fun reason => s!"{file}:{row.number}: {reason}"
  let claim ← Claim.read file row
  let n := claim.name
  let some decl := remaining[n]? | throw (locate s!"no unimplemented declaration for '{n}'")
  let body ← (claim.bind decl file row.number).mapError locate
  return (remaining.erase n,headers.insert row.number body,n :: claimed)

def implementationRows (prepared : Source.FrameSource) (src : String) : Array Source.Rows.Row :=
  let text := (prepared.expansion.map (·.source)).getD src
  Source.Rows.foldHeaders text (fun rows r =>
    if Source.RowHead.begins r.slice ["implements"] then rows.push r.toRow else rows) #[]

/-- Pass the bound headers to the ordinary body reader. The next file
    receives only declarations still awaiting an implementation. -/
def implementations (file src : String) (prepared : Source.FrameSource)
    (contracts : SharedHeaders) : Result (SharedHeaders × Source.FrameSource × List String) := do
  let rows := implementationRows prepared src
  let (remaining,headers,claimed) ← rows.foldlM (install file) (contracts,prepared.headers,[])
  return (remaining,{prepared with headers},claimed)

end Vive.Surface.Package
