-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Interface.Declaration
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Logical.Rows

/-! An interface introduces ordinary logical methods. Their first parameter
    selects an implementation and the remaining parameters name its associated
    types. Core checks the substituted signatures and specializes the calls. -/
namespace Vive.Surface.Frame.Interface

/-- As in procedure headers, parentheses continue an input group. -/
@[inline] def rowToken (state : Nat × Array Token) (t : Token) : Nat × Array Token :=
  let (depth,tokens) := state
  let tokens := match tokens.back? with
    | some prior => if depth == 0 && prior.line != t.line then tokens.push (prior.toSite.token "<line>") else tokens
    | none => tokens
  (Logical.Rows.depthAfter t.text depth,tokens.push t)

def indented (file : Option String) (source : String) (first : Nat) (scope : HeaderScope)
    (typeName? : Option TypeLookup := none) : Except String (Array Source.Declaration) := do
  let path := file.getD "<source>"
  let ts ← lex path source first
  let tokens := (ts.pop.foldl rowToken (0,#[])).2
  let end_ := ts.back!
  let tokens := (tokens.push (end_.toSite.token "<line>")).push end_
  let run := do parse file (!(← Surface.accept "pub")) scope <* Surface.expect "<eof>"
  return (← Pass.finish run {path,tokens,typeName?}).1

structure Contract where
  associated : List String
  methods : List (String × String × Callable)

def contract (calls : Callables) (site : Source.Line) (name : String) : Except String Contract := do
  let scope? := calls.protocolScope? name (calls.owner? (.atPosition site.number site.column))
  let some (_,first) := calls.firstTarget? name scope? | site.problem s!"unknown interface '{name}'"
  let group := first.frame.member.get!
  let members := group.siblings
  let methods ← members.mapM fun member => do
    let some target := Callables.protocolMember? scope? name member | site.problem s!"missing interface method '{name}.{member}'"
    let some c := calls.find? target | site.problem s!"missing interface method '{name}.{member}'"
    unless c.frame.member == some {group with name := member} && c.modulePath == first.modulePath do
      site.problem s!"ambiguous interface '{name}'"
    return (member,target,c)
  return ⟨first.typeParams.tail!,methods⟩

def binding (site : Source.Line) (method : String) (types : List String) (target : String) :
    Source.Declaration :=
  {header := {site with content := ["bind",applied method types,target]}}

private def bindImpl (calls : Callables) (d : Source.Declaration) (name receiver : String)
    (args params : List String) (c : Contract) : Except String (Array Source.Declaration) := do
  let mut entries : Std.HashMap String (Source.Line × String) := {}
  for site in d.body do
    let [member,target] := site.words | site.problem "expected a method binding"
    if entries.contains member then site.problem s!"duplicate implementation member '{member}'"
    unless (c.methods.lookup member).isSome do site.problem s!"unknown method '{name}.{member}'"
    let token := (Site.atPosition site.number site.column).token target
    let target ← match calls.definitionTarget? "" token with
      | .ok name => pure (name.getD target)
      | .error why => site.problem why
    entries := entries.insert member (site,target)
  c.methods.toArray.mapM fun (member,method,_) => do
    let some (site,target) := entries[member]? | d.header.problem s!"missing implementation of '{name}.{member}'"
    return binding site method (receiver :: args) (applied target params)

/-- Match a borrowed receiver by projection. For an owned receiver, move its
    selected payload into the call and rebuild the variant exactly on those
    exits that retain the receiver. All edges go through Core admission. -/
private def dispatch (calls : Callables) (d : Source.Declaration) (receiver method : String)
    (args params : List String) (cases : List (String × String)) (c : Callable) : Except String (Array Source.Declaration) := do
  let signature := (← c.specialize (receiver :: args)).frame
  let formals := signature.formals
  let self := c.inputs.head!
  let borrowed := self.type == some "ref<Self>"
  let retains := fun (e : Source.Exit) => e.inheritEntry || e.fields.contains self.name
  let worker := applied (calls.freshWorker ("_dispatch_" ++ Identifier.component receiver ++ "_" ++ Identifier.component method)) params
  let mut locals := #[]
  let mut arms := #[]
  let mut body := #[]
  for ((tag,ty),i) in cases.zipIdx do
    let mut slot := s!"_value{i}"
    while formals.any (·.name == slot) do slot := slot ++ "_"
    locals := locals.push (slot ++ ":" ++ (if borrowed then applied "ref" [ty] else ty))
    let label := s!"arm{i}"
    arms := arms.push [tag,slot,"->",label]
    let actuals := formals.map fun f => if f.name == self.name then slot else f.name
    let target := applied method (ty :: args)
    let emit := fun (ws : List String) => {d.header with content := .text ws}
    body := body.push (emit [label ++ ":"])
    body := body.push (emit (["call",target] ++ actuals ++ ["->",label ++ "ok",label ++ "err"]))
    for (outcome,exit_) in [("ok",signature.ok),("err",signature.err)] do
      body := body.push (emit [label ++ outcome ++ ":"])
      if !borrowed && retains exit_ then body := body.push (emit ["inject",self.name,SourceSlots.operandName tag,slot])
      body := body.push (emit ["return",outcome])
  let start := #[{d.header with content := .text ("locals" :: locals.toList)},
                 {d.header with content := .text ("match" :: Core.Syntax.Variants.matchArgs self.name arms.toList)}]
  let proc := Source.Declaration.worker d.header worker {signature with member := none} (start ++ body)
  return #[proc, binding d.header method (receiver :: args) worker]

/-- A host-selected receiver lends opaque state and a shared table. Its
    slots re-use the typed noescape provider contract, with no external
    function symbol to link. -/
private def openDispatch (calls : Callables) (d : Source.Declaration) (receiver : String)
    (args : List String) (c : Contract) : Except String (Array Source.Declaration) := do
  let mut rows := #[]
  let mut methods := #[]
  for (member,method,call) in c.methods do
    unless call.frame.formals.head?.any (fun f => f.live && f.type == some "ref<Self>") do
      d.header.problem "open dispatch requires a shared &Self receiver"
    let types := receiver :: args
    let specialized ← call.specialize types
    let signature := specialized.frame
    let fields := signature.formals.tail!.flatMap fun f =>
      -- The table row keeps only type and mode. The worker keeps the full signature.
      let label := if f.name == anonymousResult then "_" else f.name
      let field := label ++ (if f.live then ":" else "?:") ++ f.type.get!
      if f.live && specialized.mode f == .edit && f.type != some "mutbytes" then ["edit",field] else [field]
    rows := rows.push (member :: fields)
    let worker := calls.freshWorker ("_indirect_" ++ Identifier.component receiver ++ "_" ++ Identifier.component member)
    let proc := Source.Declaration.worker d.header worker {signature with member := none} #[]
    let header := ["private","extern","vtable","noescape","proc",worker,"=",member]
    methods := methods.push {proc with header := {proc.header with content := .text header}}
    methods := methods.push (binding d.header method types worker)
  let vis := if d.isPrivate then ["private"] else []
  let words := vis ++ ["record",receiver,"vtable"] ++ List.intercalate ["|"] rows.toList
  return #[{d with header := {d.header with content := .text words}}] ++ methods

/-- Delegate in the declared tag order. Each alternative supplies its
    sole payload as the receiver, with the variant's arguments substituted. -/
private def alternatives (calls : Callables) (site : Source.Line) (receiver : String)
    (params : List String) : Except String (List (String × String)) := do
  let error := "a bodyless impl requires a variant with one payload per case"
  let .named name args ← calls.typeScope.resolve params receiver | site.problem error
  let some origin := (calls.typeOrigins.getD name []).head? | site.problem error
  let (_,_, "variant" :: raw :: fields) := Source.recordModifiers origin.words | site.problem error
  let (_,formals) ← Core.typeApplication raw
  let sub := formals.zip (args.map Core.Ty.spelling)
  (Core.Syntax.Variants.declaredArms (Source.recordMembers fields).fields).mapM fun row => do
    let [tag,field] := row | site.problem error
    let [_,ty] := field.splitOn ":" | site.problem error
    return (tag, ← specializeType sub ty)

private def specialized (calls : Callables) (site : Source.Line) (spec : String) :
    Except String (String × List String × Contract) := do
  let (name,args) ← qualifiedApplication spec
  let c ← contract calls site name
  unless c.associated.length == args.length do
    site.problem (typeArityError name c.associated args.length)
  return (name,args,c)

def elaborate (calls : Callables) (d : Source.Declaration) : Except String (Array Source.Declaration) := do
  match d.words with
  | "extern" :: _ =>
    let decl ← d.mapCallback fun target => do
      let target := calls.nominals.shadow d.procedure.get!.name |>.call target
      let resolved := (calls.memberTarget? target).getD target
      if let some error := calls.privateReason? resolved then d.header.problem error
      return resolved
    return #[decl]
  | "impl" :: spec :: receiver :: params =>
    let (name,args,c) ← specialized calls d.header spec
    if !d.body.isEmpty then return ← bindImpl calls d name receiver args params c
    let cases ← alternatives calls d.header receiver params
    let mut result := #[]
    for (_,method,call) in c.methods do
      result := result ++ (← dispatch calls d receiver method args params cases call)
    return result
  | ["record",receiver,"dynamic",spec] =>
    let (_,args,c) ← specialized calls d.header spec
    openDispatch calls d receiver args c
  | _ => return #[d]

end Vive.Surface.Frame.Interface
