-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Index
import Vive.Surface.CoreRejection
import Vive.Surface.Driver.FrameSignature
import Vive.Surface.Frame.Arguments.Groups
import Vive.Surface.Frame.Conditions
import Vive.Surface.Frame.Forwarding
import Vive.Surface.Frame.Logical.Inputs

namespace Vive.Editor

open Lean (Json toJson)
open Lean.Lsp (Position Range SymbolKind)
open Surface (Token)

private def presentSignature (s : Surface.Driver.SignatureInfo) : Presentation := Id.run do
  let params := if s.typeParams.isEmpty then "" else
    let names := String.intercalate "," s.typeParams
    if s.kind == "function" then "[" ++ names ++ "]" else "<" ++ names ++ ">"
  let name := s.name ++ params
  let names := String.intercalate ", "
  unless s.kind == "logical" do
    if let some frame := s.frame then
      let detail := s!"{name}({names frame.entry}) ok({names frame.ok}) err({names frame.err})"
      return {detail,parameters := frame.entry.toArray}
  let implicit := if s.kind == "logical" then "read" else "val"
  let args := s.parameters.map fun p =>
    let mode := if p.mode == implicit then "" else if p.mode == "read" then "view " else p.mode ++ " "
    mode ++ p.name ++ ": " ++ p.type ++ (p.default?.map (fun n => " = " ++ toString n)).getD ""
  let effects := if s.effects.isEmpty then "" else " !{" ++ names s.effects ++ "}"
  let outcome := fun arrow (slots : List (String × String)) =>
    if slots.isEmpty then "" else arrow ++ names (slots.map fun (n,ty) =>
      if s.kind == "logical" && !n.isEmpty then n ++ ": " ++ ty else ty)
  let detail := name ++ "(" ++ names args ++ ")" ++ outcome " -> " s.success ++ outcome " ! " s.failure ++ effects
  return {detail,parameters := args.toArray}

def Symbol.signature (s : Symbol) (info : Thunk Surface.Driver.SignatureInfo) : Symbol :=
  {s with presentation := presentSignature info.get}

private structure ArgumentSites where
  cursor : Surface.Cursor
  args : Array (Position × Surface.Expr)

open Surface in
private def Document.argumentSites? (d : Document) (p : Position) (site : OpenCall) : Option ArgumentSites := do
  let head := Identifier.short site.name
  let mut raw := #[site.paren.toSite.token head, site.paren]
  let mut depth := 0
  for l in [site.paren.line:p.line+2] do
    for t in d.row l do
      if l == site.paren.line && t.column ≤ site.paren.column then continue
      if t.text == ")" then
        if depth == 0 then break
        depth := depth - 1
      if t.text == "(" then depth := depth + 1
      raw := raw.push t
  -- Incomplete calls still have an active argument after a comma or label.
  let last := raw.back!
  let end_ := Site.atPosition last.line (last.column + last.text.length)
  if last.text == "," || last.text == ":" then raw := raw.push (end_.token "0")
  raw := (raw.push (end_.token ")")).push (end_.token "<eof>")
  let tokens := Frame.Logical.markedInputs raw
  let cursor : Surface.Cursor := {path := d.path,tokens,pos := 2,logicalFrame := true}
  let read : Surface.Parse (Position × Surface.Expr) := do
    let sep := tokens[(← get).pos-1]!
    let t ← Surface.peek
    let start := if sep.toSite == t.toSite then d.start t else d.stop sep
    return (start,← Surface.Parser.argument true)
  let (args,_) ← ((Surface.Parser.arguments read).finish cursor).toOption
  return ⟨cursor,args⟩

private def Index.inputGroupsAt (i : Index) (p : Position) : Source.InputGroups := Id.run do
  for (name,s) in i.globals do
    unless s.kind == .function && contains s.range p && s.location.any (·.uri == i.doc.uri) do continue
    if let some inputs := (i.calls.find? name).bind (·.frame.logical) then return inputs.inputGroups
  return {}

open Surface in
/-- Track the selected operand through source-group and range expansion.
    A group can cover several formals. Highlight the first it supplies. -/
private def ArgumentSites.parameter? (a : ArgumentSites) (i : Index) (p : Position) (site : OpenCall)
    (fields : List Source.Formal) (target : Option Source.LogicalCall) (physical : Bool) : Option Nat := do
  let (_,active) ← a.args.findRev? fun pair => pair.1 ≤ p
  let mark := fun (e : Expr) => (e.site == active.site,e)
  let args := a.args.toList.map fun (_,e) => mark e
  let args := if args.any (fun arg => Frame.operandRange? arg.2 matches some (.fields ..)) then
      let expanded := Frame.groupArguments (i.inputGroupsAt p) target args fields Prod.snd
        (fun (selected,_) e => (selected,e)) (fun e _ => mark e) (·.name) (fun _ _ => "")
        (completeFrame := physical)
      expanded.toOption.getD args
    else args
  let (_,active) ← args.find? Prod.fst
  let names := Frame.inputLabels target
  let key := fun (f : Source.Formal) => Frame.inputLabel names f.name
  if let some (label,_) := Frame.namedArgument? active then
    return ← fields.findIdx? (fun f => key f == label.text)
  if !(Frame.argumentForm args Prod.snd matches .forwarded) then return ← args.findIdx? Prod.fst
  let named := fun (arg : Bool × Expr) => (Frame.namedArgument? arg.2).map fun (t,_) => (t,arg)
  let expand := Frame.namedRange site.paren args fields (fun arg => Frame.rangeArgument arg.2) named
    fun gap omitted labels => Frame.placeOverrides omitted labels key (fun _ => pure gap)
  let (mapped,_) ← (expand.finish {cursor := a.cursor,signature := default,file := none,logical := default}).toOption
  mapped.findIdx? Prod.fst

def Index.signatureHelp (i : Index) (p : Position) (previous : Option Index) : Option Json := do
  let site ← i.doc.openCall p
  let (name,sym) ← i.resolveCall? site.callee site.name <|> previous.bind (·.resolveCall? site.callee site.name)
  let mut s := sym
  let mut active := site.argument
  let checked := if i.error.isSome then previous.getD i else i
  let calls := checked.calls
  let receiver := name != site.name
  let key := s.callKey site.name name
  if let some c := calls.find? key then
    let sites := i.doc.argumentSites? p site
    let physical := site.explicit
    if physical then
      let info := Surface.Driver.frameSignatureInfo calls name c i.typeNames
      s := s.signature (.pure {info with kind := "physical"})
    let fields := if physical then c.frame.formals else c.inputs
    if fields.length == s.parameters.size then
      let skip := if receiver && !physical then 1 else 0
      active := (sites.bind (·.parameter? checked p site (fields.drop skip) c.frame.logical physical)).getD active + skip
  let params := s.parameters.map fun item => Json.mkObj [("label",toJson item)]
  let sig := Json.mkObj [("label",toJson s.detail),("parameters",toJson params)]
  return Json.mkObj [("signatures",toJson #[sig]),("activeSignature",toJson 0),
    ("activeParameter",toJson (min active (params.size-1)))]

end Vive.Editor
