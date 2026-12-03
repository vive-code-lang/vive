-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Interface.Declaration

/-! An interface introduces ordinary logical methods. Their first parameter
    selects an implementation and the remaining parameters name its associated
    types. Core checks the substituted signatures and specializes the calls. -/
namespace Vive.Surface.Frame.Interface

def starts (s : Substring) :=
  let row := (s.dropPrefix? "private ".toSubstring).getD s
  (row.dropPrefix? "impl<".toSubstring).isSome || keywords.any fun k => (row.dropPrefix? (k ++ " ").toSubstring).isSome

/-- Line modules share the braced declaration grammar. Indentation supplies
    the opening delimiter and line ends separate members. -/
def indented (file : Option String) (source : String) (first : Nat) :
    Except String (Array Source.Declaration) := do
  let path := file.getD "<source>"
  let ts ← lexFrame path source first
  let mut tokens := #[]
  for t in ts.pop do
    if let some prior := tokens.back? then
      if prior.line != t.line then
        tokens := tokens.push (prior.toSite.token (if prior.line == first then "{" else ";"))
    tokens := tokens.push t
  if tokens.back?.any (·.line == first) then tokens := tokens.push (ts.back!.toSite.token "{")
  tokens := (tokens.push (ts.back!.toSite.token "}")).push ts.back!
  let run := do parse file (← Surface.accept "private") <* Surface.expect "<eof>"
  return (← Pass.finish run {path,tokens}).1

structure Contract where
  associated : List String
  methods : List (String × Callable)

def contract (calls : Callables) (site : Source.Line) (name : String) : Except String Contract := do
  let find := fun member => calls.find? (name ++ "_" ++ member)
  -- Resolve candidates through find? so package aliases obey the same
  -- visibility rules as an ordinary procedure call.
  let some first := (calls.own.toList ++ calls.shared.toList).findSome? (fun (_,c) => do
    let id ← c.frame.member
    let candidate ← find id.name
    guard (candidate.frame.member.any (·.name == id.name))
    return candidate) | site.problem s!"unknown interface '{name}'"
  let group := first.frame.member.get!
  let members := group.siblings
  let methods ← members.mapM fun member => do
    let some c := find member | site.problem s!"missing interface method '{name}.{member}'"
    unless c.frame.member == some {group with name := member} && c.modulePath == first.modulePath do
      site.problem s!"ambiguous interface '{name}'"
    return (member,c)
  return ⟨first.typeParams.tail!,methods⟩

/-- Index package associations by defining procedure, independent of the
    local alias used by an implementation or one of its clients. -/
def index (calls : Callables) (entries : Associations) (shared : Associations) : Except String Associations := do
  let mut shared := shared
  for (key,types) in entries do
    if let .group name receiver := key then
      let c ← contract calls default name
      for (_,method) in c.methods do
        shared := shared.insert (method.memberKey receiver) types
  return shared

def binding (site : Source.Line) (method : String) (types : List String) (target : String) :
    Source.Declaration :=
  {header := {site with content := ["bind",applied method types,target]}}

private def bindImpl (calls : Callables) (d : Source.Declaration) (name receiver : String) (params : List String) :
    Except String (Array Source.Declaration) := do
  let c ← contract calls d.header name
  let mut entries : Std.HashMap String Source.Line := {}
  for l in d.body do
    let [kind,n,_] := l.words | l.problem "expected an interface member"
    if entries.contains n then l.problem s!"duplicate implementation member '{n}'"
    unless (if kind == "type" then c.associated.contains n else (c.methods.lookup n).isSome) do
      l.problem s!"unknown {kind} '{name}.{n}'"
    entries := entries.insert n l
  let lookup := fun n => do
    let some l := entries[n]? | d.header.problem s!"missing implementation of '{name}.{n}'"
    return (l,l.words[2]!)
  let args ← c.associated.mapM fun n => Prod.snd <$> lookup n
  let mut ds := #[]
  for (n,_) in c.methods do
    let (site,target) ← lookup n
    ds := ds.push (binding site (name ++ "_" ++ n) (receiver :: args) (applied target params))
  return ds

/-- Match a borrowed receiver by projection. For an owned receiver, move its
    selected payload into the call and rebuild the variant exactly on those
    exits that retain the receiver. All edges go through Core admission. -/
private def dispatch (d : Source.Declaration) (name receiver member : String)
    (args : List String) (c : Callable) : Except String (Array Source.Declaration) := do
  let signature := (← c.specialize (receiver :: args)).frame
  let formals := signature.formals
  let self := c.inputs.head!
  let borrowed := self.type == some "ref<Self>"
  let retains := fun (e : Source.Exit) => e.inheritEntry || e.fields.contains self.name
  let method := name ++ "_" ++ member
  let worker := "_dispatch_" ++ Identifier.component receiver ++ "_" ++ member
  let mut locals := #[]
  let mut arms := #[]
  let mut body := #[]
  for (l,i) in d.body.toList.zipIdx do
    let [tag,ty] := l.words | l.problem "expected an alternative and a receiver type"
    let mut slot := s!"_value{i}"
    while formals.any (·.name == slot) do slot := slot ++ "_"
    locals := locals.push (slot ++ ":" ++ (if borrowed then applied "ref" [ty] else ty))
    let label := s!"arm{i}"
    arms := arms.push [tag,slot,"->",label]
    let actuals := formals.map fun f => if f.name == self.name then slot else f.name
    let target := applied method (ty :: args)
    let emit := fun (ws : List String) => {l with content := .text ws}
    body := body.push (emit [label ++ ":"])
    body := body.push (emit (["call",target] ++ actuals ++ ["->",label ++ "ok",label ++ "err"]))
    for (outcome,exit_) in [("ok",signature.ok),("err",signature.err)] do
      body := body.push (emit [label ++ outcome ++ ":"])
      if !borrowed && retains exit_ then body := body.push (emit ["inject",self.name,tag,slot])
      body := body.push (emit ["return",outcome])
  let start := #[{d.header with content := .text ("locals" :: locals.toList)},
                 {d.header with content := .text (["match",self.name] ++ List.intercalate ["|"] arms.toList)}]
  let proc := Source.Declaration.worker d.header worker {signature with member := none} (start ++ body)
  return #[proc, binding d.header method (receiver :: args) worker]

/-- A host-selected receiver lends opaque state and a shared table. Its
    slots re-use the typed noescape provider contract, with no external
    function symbol to link. -/
private def openDispatch (d : Source.Declaration) (name receiver : String)
    (args : List String) (c : Contract) : Except String (Array Source.Declaration) := do
  let mut rows := #[]
  let mut methods := #[]
  for (member,call) in c.methods do
    unless call.frame.formals.head?.any (fun f => f.live && f.type == some "ref<Self>") do
      d.header.problem "open dispatch requires a shared ref<Self> receiver"
    let types := receiver :: args
    let specialized ← call.specialize types
    let signature := specialized.frame
    for f in specialized.inputs.tail! do
      if specialized.mode f == .take || (specialized.mode f == .edit && f.type != some "mutbytes") then
        d.header.problem s!"open method '{member}' cannot write back or transfer input '{f.name}'"
    let fields := signature.formals.tail!.map fun f =>
      f.name ++ (if f.live then ":" else "?:") ++ f.type.get!
    rows := rows.push (member :: fields)
    let worker := "_indirect_" ++ Identifier.component receiver ++ "_" ++ member
    let proc := Source.Declaration.worker d.header worker {signature with member := none} #[]
    let header := ["private","foreign","trusted","nounwind","noescape","proc",worker,"vtable",member] ++ proc.frameWords
    methods := methods.push {proc with header := {proc.header with content := .text header}}
    methods := methods.push (binding d.header (name ++ "_" ++ member) types worker)
  let vis := if d.isPrivate then ["private"] else []
  let words := vis ++ ["record",receiver,"vtable"] ++ List.intercalate ["|"] rows.toList
  return #[{d with header := {d.header with content := .text words}}] ++ methods

def elaborate (calls : Callables) (d : Source.Declaration) : Except String (Array Source.Declaration) := do
  match d.words with
  | "foreign" :: _ =>
    let decl ← d.mapCallback fun target => do
      let target := calls.nominals.shadow d.procedure.get!.name |>.call target
      let resolved := (calls.memberTarget? target).getD target
      if let some error := calls.privateReason? resolved then d.header.problem error
      return resolved
    return #[decl]
  | "impl" :: name :: receiver :: params => bindImpl calls d name receiver params
  | ["record",receiver,"dynamic",spec] | ["dynamic",spec,receiver] =>
    let (name,args) ← qualifiedApplication spec
    let c ← contract calls d.header name
    unless c.associated.length == args.length do
      d.header.problem s!"expected associated types {String.intercalate ", " c.associated} for '{name}'"
    if d.body.isEmpty then return ← openDispatch d name receiver args c
    let mut result := #[]
    for (member,call) in c.methods do
      result := result ++ (← dispatch d name receiver member args call)
    return result
  | _ => return #[d]

end Vive.Surface.Frame.Interface
