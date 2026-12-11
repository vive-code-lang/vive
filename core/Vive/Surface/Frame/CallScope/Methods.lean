-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Variables
import Vive.Source.StorageOps
import Vive.Std.Manifest
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Syntax.Cursor

/-! Select a method and receiver through the caller’s imports and type aliases. -/
namespace Vive.Surface.Frame.Callables

/-- Look up a method among the receiver's implementations, through the
    caller's imports. Aliases of the same declaration count once. -/
def boundMember? (s : Callables) (ty method : String) (receiver : Core.Ty) : Except String (Option String) := do
  if s.associated.isEmpty then return none
  let exact := receiver.spelling
  let keys := match receiver with | .named n (_::_) => [exact,n] | _ => [exact]
  let mut found := none
  for r in keys do
    for protocol in s.associated.protocols.getD r {} do
      for (label,_) in s.memberSpellings (.protocol protocol) do
        let n := label ++ "_" ++ method
        let some c := s.find? n | continue
        let some id := c.frame.member | continue
        if id.name != method || id.protocol != protocol then continue
        unless s.associated.entries.contains (c.memberKey r) ||
            (s.package.isNone && s.associated.entries.contains (.group id.protocol r)) do continue
        let key := c.memberKey exact
        if let some (other,prior) := found then
          if other != key then
            throw s!"ambiguous method '{method}' on {ty}. Qualify the call with its interface"
          if prior <= n then continue
        found := some (key,n)
  return found.map Prod.snd

private def referenceMode (s : Callables) (f : Source.Formal) (actual : Option String) :=
  if f.type.any s.reborrows && !actual.any s.reborrows then "&" else ""

/-- A stored field cannot contain a reference. A named input may
    already be a reference, in which case it passes through. -/
def forwardedMode (s : Callables) (c : Callable) (lookup : String → Option String)
    (f : Source.Formal) (e : Expr) : String :=
  match c.mode f with
  | .read => s.referenceMode f (if let .name n := e then lookup n.text else none)
  | mode => mode.argument

structure Receiver where
  place : Expr
  ty : String

/-- Use the selected procedure's first live input to edit or borrow a
    place. A transfer still needs an explicit move. -/
def receiverMode (s : Callables) (c : Callable) (ty : String) : String := Id.run do
  let some f := c.frame.formals.find? (·.live) | return ""
  match c.mode f with
  | .edit => return "edit"
  | .read => return s.referenceMode f (some ty)
  | _ => return ""

def receiverInput (s : Callables) (c : Callable) (r : Receiver) : Expr × String :=
  (r.place,s.receiverMode c r.ty)

def receiverHeads (ty : String) : Except String (List String) := do
  let (name,args) ← Core.typeApplication ty
  if let ("ref",[pointee]) := (name,args) then
    return [name,(← Core.typeApplication pointee).1]
  return [name]

/-- A storage receiver can call a free procedure unless the full name is
    an instruction. Protocol and control namespaces keep their own rules. -/
private def physicalName (root name : String) : Bool :=
  Vive.Std.Library.all.any (·.name == root) ||
    ["call","edit","lock","ranges","split","table","type"].contains root ||
    ((Core.reservedTypeName root || ["borrow","fp","int","read","select","value"].contains root) &&
      Source.StorageOp.isVerb name)

/-- A shared method list can include a sibling the caller cannot import
    or a spelling shadowed by a local declaration. -/
private def provider? (s : Callables) (name owner : String) : Option Callable :=
  (s.find? name).filter fun c => c.modulePath.getD "" == owner

private def receiverType? (s : Callables) (c : Callable) : Option Core.Ty := do
  let arg ← c.frame.formals.find? (·.live)
  return (← ({s with parameters := c.typeParams} : Callables).storageType? (← arg.type)).referent

/-- Substitution preserves a closed type and the outer constructor of an open
    type. Keep candidate order, including for different import qualifiers. -/
private def providerIndex (s : Callables) (names : MemberSpellings) : Option (Core.Ty → MemberSpellings) := Id.run do
  let mut exacts : Std.HashMap Core.Ty (List (Nat × (String × String))) := {}
  let mut heads : Std.HashMap UInt64 (List (Nat × (String × String))) := {}
  for n in names.reverse, i in [0:names.length] do
    let some ty := (s.provider? n.1 n.2).bind s.receiverType? | continue
    if ty matches .var _ then return none
    if Core.TypeGrowth.isGround ty then
      exacts := exacts.insert ty ((i,n) :: exacts.getD ty [])
    else
      heads := heads.insert ty.headHash ((i,n) :: heads.getD ty.headHash [])
  return some fun ty => ((exacts.getD ty []).merge (heads.getD ty.headHash []) (·.1 ≥ ·.1)).map Prod.snd

/-- One lazy index per overloaded method, shared by procedures in the same file. -/
def indexProviders (s : Callables) : Callables :=
  let scope (members : MemberNames) :=
    members.fold (fun (out : MemberNames) key group =>
      if key matches .provider _ && group.names matches _ :: _ :: _ then
        let names := group.names
        out.insert key {names, select? := Thunk.mk fun _ => s.providerIndex names}
      else out) members
  {s with members := scope s.members,
          package := s.package.map fun p => {p with members := p.members.map scope} }

/-- Compare the providers of this spelling through the same aliases as
    an ordinary call. The first live input must match the actual receiver. -/
private def providerTarget? (s : Callables) (receiver : Core.Ty) (method : String) : Except String (Option String) := do
  let stem := Source.Targets.name method
  let mut found := none
  for (name,owner) in s.memberSpellings (.provider stem) (some receiver) do
    let some c := s.provider? name owner | continue
    let some t := s.receiverType? c | continue
    unless (t.receiverBindings? receiver).isSome do continue
    -- A mixed module offers only callable source names. Import qualifiers
    -- for the same declaration resolve to one symbol.
    let some symbol := s.package.elim (some (name.splitOn ".").getLast!) (·.symbol? name) | continue
    let key := (c.modulePath,symbol)
    if let some (other,prior) := found then
      if other != key then
        throw s!"ambiguous method '{stem}' on {receiver.spelling} from '{prior}' and '{name}'. Use its full name"
      if prior <= name then continue
    found := some (key,name)
  return found.map fun (_,name) => name ++ method.drop stem.length

/-- Try type-specific methods before the free procedure in the caller's scope. -/
def methodTarget? [Monad m] [MonadLiftT (Except String) m] (s : Callables)
    (ty method : String) (allowFree : Bool) (findCall : String → m (Option String))
    (observe : Core.Ty → String → m Unit := fun _ _ => pure ()) : m (Option String) := do
  if ty == "mutbytes" && method == "write" then return none
  let spelling := unanchored ty
  let written ← liftM (receiverHeads spelling)
  let select (heads : List String) := heads.findSomeM? fun head => findCall (head ++ "_" ++ method)
  if let some target ← select written then return some target
  let storage := s.storageType? ty
  if let some type := storage then
    observe type.referent method
    if let some target ← liftM (s.boundMember? ty method type.referent) then return some target
  if let some aliases := s.aliasScope.bind (·.get.toOption) then
    if written.any (fun n => (aliases.alias? n).isSome) then
      let expanded ← liftM (aliases.resolve s.parameters spelling)
      let heads ← liftM (receiverHeads expanded.spelling)
      if let some target ← select (heads.filter (!written.contains ·)) then
        return some target
  unless allowFree do return none
  if let some target ← findCall method then return some target
  let some receiver := storage | return none
  liftM (s.providerTarget? receiver.referent method)

def receiverTarget? [Monad m] [MonadLiftT (Except String) m] (s : Callables)
    (t : Token) (cursor : Cursor) (typeOf : String → m (Option String))
    (indexedType : Expr → m (Option String)) (findCall : String → m (Option String))
    (observe : Core.Ty → String → m Unit := fun _ _ => pure ()) : m (Option (Receiver × String)) := do
  let stem := Source.Targets.name t.text
  let root :: rest := stem.splitOn "." | return none
  if rest.isEmpty then return none
  let fields := rest.dropLast
  let key := ".".intercalate (root :: fields)
  let method := t.text.drop (key.length + 1)
  let start := cursor.placeExpr {t with text := root}
  let select := fun (owner : Expr) (name : String) =>
    let field := t.toSite.token name
    match cursor.values? with
    | some symbols => selectedField symbols owner field
    | none => Expr.field owner field
  let place := fields.foldl select start
  let named ← typeOf (selectedPath cursor.values? key)
  let some ty ←
    if named.isNone && ((fieldPath place).1 matches .index ..) then indexedType place else pure named
    | return none
  let allowFree := !s.package.any (·.qualifier root) && !physicalName root stem
  let some target ← s.methodTarget? ty method allowFree findCall observe | return none
  return some (⟨place,ty⟩,target)

end Vive.Surface.Frame.Callables
