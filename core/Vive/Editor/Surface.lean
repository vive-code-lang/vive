-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Index
import Vive.Surface.CoreRejection
import Vive.Surface.Driver.FrameSignature
import Vive.Surface.Frame.Arguments.Groups
import Vive.Surface.Frame.Closure.Scope
import Vive.Surface.Frame.Conditions
import Vive.Surface.Frame.Forwarding
import Vive.Surface.Frame.Logical.Inputs

namespace Vive.Editor

open Lean (Json toJson)
open Lean.Lsp (Position Range SymbolKind)
open Surface (Token)

private def presentSignature (s : Surface.Driver.SignatureInfo) : Presentation := Id.run do
  let params := if s.typeParams.isEmpty then "" else "<" ++ String.intercalate "," (s.typeParams.map Surface.spellType) ++ ">"
  let name := Surface.spellTarget s.name ++ params
  let names := String.intercalate ", "
  unless s.kind == "logical" do
    if let some frame := s.frame then
      let detail := s!"{name}({names frame.entry}) ok({names frame.ok}) err({names frame.err})"
      return {detail,parameters := frame.entry.toArray}
  let args := s.parameters.map fun p =>
    let mode := if p.mode == "read" then "" else p.mode ++ " "
    mode ++ Surface.spellPlace p.name ++ ": " ++ p.type ++ (p.default?.map (fun n => " = " ++ toString n)).getD ""
  let effects := if s.effects.isEmpty then "" else " !{" ++ names s.effects ++ "}"
  let outcome := fun arrow (slots : List (String × String)) =>
    if slots.isEmpty then "" else arrow ++ names (slots.map fun (n,ty) =>
      if n.isEmpty then ty else Surface.spellPlace n ++ ": " ++ ty)
  let detail := name ++ "(" ++ names args ++ ")" ++ outcome " -> " s.success ++ outcome " ! " s.failure ++ effects
  return {detail,parameters := args.toArray}

def Symbol.signature (s : Symbol) (info : Thunk Surface.Driver.SignatureInfo) : Symbol :=
  {s with presentation := presentSignature info.get}

/-- A captured group retains its enclosing `Logical.Parameter.slotName`.
    A shadowed slot also carries the enclosing worker's identity. -/
private def capturedPlace (slot : String) :=
  if !Identifier.privateName slot then slot else
    let path := slot.drop Identifier.privatePrefix.length
    let name := if path.contains '`' && !path.contains '#' then slot else Surface.Frame.Closure.workerLabel slot
    if !Identifier.privateName name then name else
      let member := name.drop Identifier.privatePrefix.length
      if member.contains '`' then member.replace "`" "." else name

def shownWorker (c : Surface.Frame.Callable) :=
  if !c.lexical then c else
    let inputs := Surface.Frame.inputLabels c.frame.logical
    {c with frame := c.frame.relabel fun slot => if inputs.contains slot then slot else capturedPlace slot}

/-- A worker input and a captured lender can have the same public label.
    Explain the two roles without changing the spelling of the call. -/
def Symbol.lenderNote? (s : Symbol) : Option String := do
  let fn ← s.lexical?
  let lenders := fn.frame.withTypes fun ty => fn.frame.formals.filterMap fun f => do
    let spelling ← ty f
    let .ok (_,some origins) := Frontend.Header.annotation f.name spelling | none
    return (f,origins)
  guard (!lenders.isEmpty)
  let labels := Surface.Frame.inputLabels fn.frame.logical
  let label := fun n => SourceSlots.operandLabel (capturedPlace (labels.getD n n))
  let inputs := Std.HashMap.ofList (fn.inputs.map fun f => (label f.name,f.name))
  let shared := lenders.flatMap fun (_,origins) => origins.roots.filterMap fun n =>
    let shown := label n
    if inputs[shown]?.any (· != n) then some shown else none
  guard (!shared.isEmpty)
  let quote := fun n => "'" ++ Surface.spellPlace (label n) ++ "'"
  let lender := fun n =>
    if !shared.contains (label n) then quote n
    else (if inputs[label n]? == some n then "input " else "captured place ") ++ quote n
  let notes := lenders.filterMap fun (f,origins) => do
    guard (origins.roots.any (shared.contains ∘ label))
    let views := match origins with
      | .product a b => lender a ++ " and " ++ lender b ++ ", in that order"
      | _ => " or ".intercalate (origins.roots.map lender)
    let result := if f.name == SourceSlots.anonymousResult then "The result" else quote f.name
    return result ++ " uses " ++ views ++ "."
  guard (!notes.isEmpty)
  return "\n".intercalate notes

@[inline] def startsName (key : String) :=
  let c := key.front
  c.isAlpha || c == '_' || c == '`'

def Document.wordIn? (d : Document) (site : Lean.Lsp.Range) :=
  (d.row (site.start.line+1)).find? fun t => startsName t.text && contains site (d.start t)

-- A bare label before a colon is literal. Other words can bind a parameter.
def expandPlace (env : Surface.Frame.Substitution.Bindings) (t : Token) (label : Bool) :=
  if label && !t.text.contains '{' then t
  else {t with text := Surface.Frame.bindName env t.text}

/-- A supplied quoted symbol can be part of a computed worker name. -/
def workerTerms (env : Surface.Frame.Substitution.Bindings) (row : Array Token)
    (lexical : Token → Bool := fun _ => false) :=
  let supplied := fun t : Token => t.text.front == '`' && (env.contains (Surface.Frame.Family.operandKey t.text) || lexical t)
  Surface.Frame.rowTemplate (if !row.any supplied then row else
    row.map fun t => if supplied t then {t with role := .composed []} else t)

/-- Use one worker's substitutions for both the callee and its operands.
    Apply them to the current buffer even while an edit is unfinished. -/
private def Index.signatureRow (i : Index) (d : Document) (line : Nat)
    (selected : Option Surface.Frame.Substitution.Bindings := none) : Array Token :=
  let row := d.row line
  match selected <|> i.templates.get[line]? with
  | none => row
  | some env =>
    let terms := workerTerms env row fun t =>
      (i.localKind? .function (d.start t) t.unquoted.text).any (·.lexical?.isSome)
    terms.mapIdx fun j t => expandPlace env t
      (terms[j+1]?.any (·.text == ":") || (j > 0 && terms[j-1]!.text == "."))

private structure ArgumentSites where
  cursor : Surface.Cursor
  args : Array (Position × Surface.Expr)

open Surface in
private def Document.argumentSites? (d : Document) (p : Position) (site : OpenCall) (rowAt : Nat → Array Token) : Option ArgumentSites := do
  let head := Identifier.short site.name
  let mut raw := #[site.paren.toSite.token head, site.paren]
  let mut depth := 0
  for l in [site.paren.line:p.line+2] do
    for t in rowAt l do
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
  let cursor : Surface.Cursor := {path := d.path,tokens,pos := 2}
  let read : Surface.Parse (Position × Surface.Expr) := do
    let sep := tokens[(← get).pos-1]!
    let t ← Surface.peek
    let start := if sep.toSite == t.toSite then d.start t else d.stop sep
    return (start,← Surface.Parser.argument)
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
    fun gap omitted labels => Frame.placeOverrides omitted labels key (fun _ _ => pure gap)
  let (mapped,_) ← (expand.finish {cursor := a.cursor,signature := default,file := none,logical := default}).toOption
  mapped.findIdx? Prod.fst

def Index.signatureHelp (i : Index) (p : Position) (previous : Option Index) : Option Json := do
  let checked := if i.error.isSome then previous.getD i else i
  let current := checked.signatureRow i.doc (p.line+1)
  let rowAt := fun line => if line == p.line+1 then current else checked.signatureRow i.doc line
  let site ← i.doc.openCall p (rowAt := rowAt)
  -- An incomplete argument list still uses the last checked lexical worker.
  let generated := checked.templates.get.contains site.callee.line
  let bound : Option Callee := do
    guard (generated || i.error.isSome)
    let word ← i.doc.wordIn? (i.doc.span (site.callee,site.callee))
    let s ← checked.localKind? .function (i.doc.start word) (i.doc.nameAt word).1
    let call := checked.localCallee site.name s generated
    guard (call.receiver || s.lexical?.isSome || (generated && !checked.families.isEmpty))
    guard (call.receiver || s.location.any (·.uri == i.doc.uri))
    return call
  let callee ← bound <|> i.resolveCall? site.callee site.name <|> previous.bind (·.resolveCall? site.callee site.name)
  let mut s := callee.symbol
  let mut active := site.argument
  let calls := checked.calls
  if let some c := callee.frame? calls then
    let env := if generated && c.lexical then (checked.supplied? s).bind (·.caller?) else none
    let read := env.elim rowAt fun vars line => checked.signatureRow i.doc line (some vars)
    let sites := i.doc.argumentSites? p site read
    let physical := site.explicit
    if physical then
      let name := if !generated then site.name else if c.lexical then s.name else callee.key
      let info := Surface.Driver.frameSignatureInfo calls name (shownWorker c) i.typeNames
      s := s.signature (.pure {info with kind := "physical"})
    let fields := if physical then c.frame.formals else c.inputs
    if fields.length == s.parameters.size then
      let skip := if callee.receiver && !physical then 1 else 0
      active := (sites.bind (·.parameter? checked p site (fields.drop skip) c.frame.logical physical)).getD active + skip
  let params := s.parameters.map fun item => Json.mkObj [("label",toJson item)]
  let sig := Json.mkObj [("label",toJson s.detail),("parameters",toJson params)]
  let sig := s.lenderNote?.elim sig fun note => sig.setObjVal! "documentation" (toJson note)
  return Json.mkObj [("signatures",toJson #[sig]),("activeSignature",toJson 0),
    ("activeParameter",toJson (min active (params.size-1)))]

end Vive.Editor
