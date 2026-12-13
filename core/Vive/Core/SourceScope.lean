import Vive.Analysis.NameIndex
import Vive.Core.IR.Declarations
import Vive.Core.Result.Location
import Vive.Source.Visibility

/-! Source locations and procedure names shared by the parser and checker. -/
namespace Vive.Core

/-- Internal continuation for the source refusal-propagation operator. -/
def Check.refusalLabel := "return err"

/-- Format the failing operation only on an error. A resolved label and the
    actual call make ownership and grant diagnostics actionable at the source. -/
def Proc.atInstruction (p : Proc) (pc : Nat) (result : Result α) : Result α :=
  result.mapError fun msg =>
    let line := p.body[pc]!
    let label := (p.labels.find? (·.2 == pc)).map (·.1) |>.getD (toString pc)
    s!"{line.location}: {msg} ({p.sourceName}/{label}: {String.intercalate " " line.words})"

/-- The original spelling leads back to the owner's local table even
    when linking has assigned the private declaration a fresh name. -/
abbrev PeerOrigins := Std.HashMap (String × String) (Option String)

def peerOrigins (procs : List Proc) : Thunk PeerOrigins := Thunk.mk fun _ =>
  procs.foldl (fun index p =>
    match p.peer? with
    | none => index
    | some sibling =>
      let key := (sibling,p.name)
      index.insert key (if index.contains key then none else some p.origin)) {}

abbrev ProcIndex (ps : List Proc) :=
  {get : String → Option Proc // ∀ n, get n = ps.find? (·.name == n)}

def procIndex (ps : List Proc) : Thunk (ProcIndex ps) :=
  Thunk.mk fun _ => ⟨(Analysis.NameIndex.first Proc.name ps).get,fun _ => rfl⟩

/-- Source-order declarations with indexed module-local and public lookup. -/
structure ProcedureScope where
  procs : List Proc
  locals : Std.HashMap (String × String) Proc := {}
  publics : Std.HashMap String Proc := {}
  names : Std.HashMap String String := {}
  peerOrigins : Thunk PeerOrigins := Vive.Core.peerOrigins procs
  linked : Thunk (ProcIndex procs) := procIndex procs

/-- Canonical identity lookup is independent of lexical visibility. -/
def ProcedureScope.linked? (s : ProcedureScope) (name : String) :=
  s.linked.get.val name

def ProcedureScope.index (procs : List Proc) : Result (ProcedureScope × Std.HashSet String) := do
  let mut locals : Std.HashMap (String × String) Proc := {}
  let mut publics : Std.HashMap String Proc := {}
  let mut names : Std.HashMap String String := {}
  let mut shared : Std.HashSet String := {}
  for p in procs do
    let key := (p.origin, p.name)
    if locals.contains key || (!p.isPrivate && publics.contains p.name) then
      throw s!"{p.location}: duplicate procedure '{p.name}'"
    locals := locals.insert key p
    if !p.isPrivate then publics := publics.insert p.name p
    if names.contains p.name then shared := shared.insert p.name
    else names := names.insert p.name p.location
  return ({procs,locals,publics,names},shared)

def ProcedureScope.checkNames (procs : List Proc) : Result Unit := do
  discard <| ProcedureScope.index procs

/-- A private disposer needs a fixed identity when record layout is
    checked. A package fixes all private workers for later imports. -/
inductive PrivateLinks where
  | file
  | archive
  | disposers (workers : Std.HashSet (String × String))

def Program.privateLinks (p : Program) (archive : Bool) : PrivateLinks :=
  if archive then .archive else
    match p.records.filterMap (·.privateDisposer?) with
    | [] => .file
    | workers => .disposers (Std.HashSet.ofList workers)

def PrivateLinks.isFile (links : PrivateLinks) := links matches .file

def PrivateLinks.fixed (links : PrivateLinks) (d : Proc) :=
  match links with
  | .file => false
  | .archive => true
  | .disposers workers => workers.contains (d.origin,d.name)

def ProcedureScope.assignName (shared : Std.HashSet String) (links : PrivateLinks) (p : Proc) (i : Nat) : Proc :=
  if links.fixed p && p.isPrivate then
    {p with name := s!"{p.name}@{p.origin}"}
  else if p.isPrivate && shared.contains p.name then
    {p with name := s!"{p.name}@{i}"}
  else p

def ProcedureScope.bind (procs : List Proc) (links := PrivateLinks.file) : Result ProcedureScope := do
  let (scope, shared) ← ProcedureScope.index procs
  if shared.isEmpty && links.isFile then return scope
  let mut locals := scope.locals
  let mut names := scope.names
  let mut linked := #[]
  let mut ids : Std.HashSet String := {}
  for (p, i) in procs.zipIdx do
    let d := ProcedureScope.assignName shared links p i
    if d.name != p.name then locals := locals.insert (p.origin, p.name) d
    -- '@' is unspellable in source; a programmatic declaration could still collide with a generated ID.
    if ids.contains d.name then throw "duplicate procedure name"
    ids := ids.insert d.name
    -- Keep the defining location for private-name diagnostics.
    names := names.insertIfNew d.name d.location
    linked := linked.push d
  return { scope with procs := linked.toList, linked := procIndex _, locals, names }

/-- Imported bodies have already bound their private names in their defining module. -/
def ProcedureScope.addImports (scope : ProcedureScope) (procs : List Proc) : Result ProcedureScope := do
  if procs.isEmpty then return scope
  let mut out := scope
  let mut ids := Std.HashSet.ofList (scope.procs.map (·.name))
  for d in procs do
    if ids.contains d.name then throw s!"{d.location}: duplicate linked procedure '{d.name}'"
    ids := ids.insert d.name
    out := {out with
      names := out.names.insert d.name d.location
      publics := if d.isPrivate then out.publics else out.publics.insert d.name d}
  return {out with procs := scope.procs ++ procs, linked := procIndex _}

private def ProcedureScope.privateReason? (scope : ProcedureScope) (origin name : String) : Option String := do
  let location ← scope.names[name]?
  if scope.locals.contains (origin, name) || scope.publics.contains name then none
  else if (scope.peerOrigins.get[(origin,name)]?).any Option.isNone then
    some (Source.ambiguousPeerMessage name)
  else some (Source.privateMemberMessage "procedure" name location)

def ProcedureScope.resolve (scope : ProcedureScope) (origin name : String)
    (kind := "procedure") : Result Proc := do
  if let some d := scope.locals[(origin, name)]? then return d
  if let some d := scope.publics[name]? then return d
  if let some reason := scope.privateReason? origin name then throw reason
  throw s!"unknown {kind} '{name}'"

def ProcedureScope.peerTarget? (scope : ProcedureScope) (site : LayoutSite) (name : String) : Option Proc :=
  match scope.peerOrigins.get[(site.file,name)]? with
  | some (some owner) =>
    (scope.locals[(owner,name)]?).filter fun target => target.origin == owner && target.grants site
  | _ => none

/-- Ordinary declarations retain their priority. A named private grant is
    visible only to a call authored in the permitted sibling. -/
def ProcedureScope.resolveCall (scope : ProcedureScope) (site : LayoutSite) (name : String) : Result Proc :=
  match scope.resolve site.file name with
  | .ok q => .ok q
  | .error e =>
    match scope.peerTarget? site name with
    | some q => .ok q
    | none => .error e

/-- A private call in a template names one helper of the issuing file.
    Imported private bodies already have stable linker identities. -/
def ProcedureScope.resolveAt (s : ProcedureScope) (site : LayoutSite) (issuedIn : Option String)
    (name : String) : Result Proc :=
  match issuedIn with
  | none => s.resolveCall site name
  | some file =>
    let owns := fun (q : Proc) => q.isPrivate && q.origin == file
    let id := name ++ "@" ++ file
    match (s.locals[(file,name)]?).filter owns <|> (s.linked? id).filter owns with
    | some q => .ok q
    | none => .error s!"unknown private procedure '{name}' in {file}"

/-- An expanded template can name a private worker in the issuing file.
    Ordinary binding operands resolve in the implementing module. -/
def ProcedureScope.resolveBinding (s : ProcedureScope) (origin name : String) (issuer? : Option String) (kind := "procedure") :=
  match issuer? with
  | none => s.resolve origin name kind
  | some file => s.resolveAt origin (some file) name

/-- A bare statement can spell a built-in operation and a private procedure.
    Only look for the latter when explaining a failed instruction. -/
def Check.atStatement (scope : ProcedureScope) (origin : String) (line : Line) (r : Result α) : Result α :=
  r.mapError fun msg =>
    let name := ((line.words.headD "").splitOn "<").head!
    let context := match scope.privateReason? origin name with
      | some reason => s!"{msg}. For a procedure call, {reason}"
      | none => msg
    s!"{line.location}: {context}"

end Vive.Core
