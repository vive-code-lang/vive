-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Variables
import Vive.Source.StorageOps
import Vive.Std.Manifest
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Syntax.Cursor

/-! Select a method and receiver through the caller’s imports and type aliases. -/
namespace Vive.Surface.Frame.Callables

@[inline] private def memberProcedure? (s : Callables) (protocol method : String)
    (alias : InterfaceAlias) : Option (String × Callable) := do
  let name := alias.qualifier ++ "_" ++ method
  let c ← s.find? name
  let id ← c.frame.member
  guard (id.protocol == protocol && id.name == method)
  return (name,c)

private def declaring (s : Callables) (method : String) :=
  let local_ := s.members.declaring.getD method {}
  match s.package with
  | none => local_
  | some pkg => (pkg.members.get.declaring.getD method {}).union local_

/-- Start with the smaller set of protocols. A match still needs a
    visible member and the receiver's binding for that declaration. -/
private def candidates (s : Callables) (receiver method : String) :=
  let bound := s.associated.protocols.getD receiver {}
  if bound.size ≤ 1 then bound else
  let names := s.declaring method
  if names.size < bound.size then names.filter bound.contains else bound

private def qualifiedChoices (method : String) (owners : List String) : String :=
  let names := (owners.map (· ++ "." ++ method)).eraseDups.mergeSort (· ≤ ·)
  s!"Pass the receiver first to one of {String.intercalate ", " names}."

/-- An unconstrained parameter has no implementation to select. Only
    suggest interface names that the caller can actually resolve. -/
private def unboundMember? (s : Callables) (param method : String) : Option String := do
  let methods := (s.declaring method).toList.flatMap fun protocol =>
    (s.interfaceNames protocol).filterMap fun alias => do
      let (_,c) ← s.memberProcedure? protocol method alias
      return (alias.qualifier,c)
  let (name,c) ← methods.head?
  let reason := s!"method '{method}' on type parameter '{param}' needs an interface"
  unless methods.all (·.1 == name) do
    return s!"{reason}. {qualifiedChoices method (methods.map Prod.fst)}"
  let mode := c.mode (← c.frame.formals.find? (·.live))
  if mode == .take then
    return s!"{reason}. Call '{name}.{method}' and pass the receiver first with 'move'."
  let marker := if mode == .edit then " with 'edit'" else ""
  return s!"{reason}. Pass the receiver first{marker} to '{name}.{method}'. In an indented file, you can select 'calls {name}: {method}'."

/-- Look up a method among the receiver's implementations, through the
    caller's imports. Aliases of the same declaration count once. -/
def boundMember? (s : Callables) (ty method : String) (receiver : Core.Ty) : Except String (Option String) := do
  if s.associated.isEmpty then return none
  let exact := receiver.spelling
  let keys := match receiver with | .named n (_::_) => [exact,n] | _ => [exact]
  let mut found := none
  for r in keys do
    for protocol in s.candidates r method do
      for member in s.interfaceNames protocol do
        let some (n,c) := s.memberProcedure? protocol method member | continue
        unless s.associated.entries.contains (c.memberKey r) ||
            (s.package.isNone && member.qualifier == protocol && s.associated.entries.contains (.group protocol r)) do continue
        let key := c.memberKey exact
        if let some (other,prior) := found then
          if other != key then
            let owner := prior.dropRight (method.length + 1)
            throw s!"ambiguous method '{method}' on {ty}. {qualifiedChoices method [owner,member.qualifier]}"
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
      Source.StorageOp.isVerb (Source.Targets.name name))

/-- A shared method list can include a sibling the caller cannot import
    or a spelling shadowed by a local declaration. -/
private def provider? (s : Callables) (entry : ProviderAlias) : Option Callable :=
  (s.find? entry.name).filter fun c => c.modulePath.getD "" == entry.origin

private def receiverType? (s : Callables) (c : Callable) : Option Core.Ty := do
  let arg ← c.frame.formals.find? (·.live)
  let ty := unanchored (← arg.type)
  return (← (s.typeScope.resolve c.typeParams ty).toOption).referent

/-- Substitution preserves a closed type and the outer constructor of an
    open type. A bare parameter can match any receiver. Keep the original
    ordering of candidates for alias selection and ambiguity diagnostics. -/
private def providerIndex (s : Callables) (names : List ProviderAlias) : ProviderIndex := Id.run do
  let mut index : ProviderIndex := {}
  for entry in names.reverse, i in [0:names.length] do
    let some ty := (s.provider? entry).bind s.receiverType? | continue
    let candidate := (i,entry)
    if ty matches .var _ then
      index := {index with anyType := candidate :: index.anyType}
    else if Core.TypeGrowth.isGround ty then
      index := {index with exacts := index.exacts.insert ty (candidate :: index.exacts.getD ty [])}
    else
      let key := ty.headHash
      index := {index with heads := index.heads.insert key (candidate :: index.heads.getD key [])}
  return index

private def providerNames (s : Callables) (method : String) (receiver : Core.Ty) : List ProviderAlias :=
  s.memberNames fun members => Id.run do
    let names := members.providers.getD method []
    unless names matches _ :: _ :: _ do return names
    let some delayed := members.indexes.get[method]? | return names
    let index := delayed.get
    let typed := (index.exacts.getD receiver []).merge (index.heads.getD receiver.headHash []) (·.1 ≥ ·.1)
    return (typed.merge index.anyType (·.1 ≥ ·.1)).map Prod.snd

/-- A file that uses no overloaded method can share the imported aliases
    without traversing every group. Prepare each receiver index on demand. -/
def indexProviders (s : Callables) : Callables :=
  let scope (members : MemberNames) :=
    let groups := members.providers
    let indexes := Thunk.mk fun _ =>
      groups.fold (fun (out : Std.HashMap String (Thunk ProviderIndex)) method names =>
        if names matches _ :: _ :: _ then out.insert method (Thunk.mk fun _ => s.providerIndex names)
        else out) {}
    {members with indexes}
  {s with members := scope s.members,
          package := s.package.map fun p => {p with members := p.members.map scope} }

/-- Compare the providers of this spelling through the same aliases as
    an ordinary call. The first live input must match the actual receiver. -/
private def providerTarget? (s : Callables) (receiver : Core.Ty) (stem : String) : Except String (Option String) := do
  let mut found := none
  for entry in s.providerNames stem receiver do
    let name := entry.name
    let some c := s.provider? entry | continue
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
  return found.map Prod.snd

/-- Try type-specific methods before the free procedure in the caller's scope. -/
def methodTarget? [Monad m] [MonadLiftT (Except String) m] (s : Callables)
    (path : String) (site : Site) (ty method : String) (allowFree : Bool) (findCall : String → m (Option String))
    (observe : Core.Ty → String → m Unit := fun _ _ => pure ()) : m (Option String) := do
  if ty == "mutbytes" && method == "write" then return none
  let spelling := unanchored ty
  let written ← liftM (receiverHeads spelling)
  let select (heads : List String) := heads.findSomeM? fun head => findCall (head ++ "_" ++ method)
  if let some target ← select written then return some target
  let stem := Source.Targets.name method
  let applied := fun n => if stem == method then n else s.nominals.call (n ++ method.drop stem.length)
  let member (result : Except String (Option String)) : m (Option String) :=
    match result with
    | .ok name => pure (name.map applied)
    | .error why => liftM (failAt path site "S_CALL" why)
  let scope := s.typeScope
  let storage := scope.resolve s.parameters spelling
  if let .ok type := storage then
    observe type.referent stem
    if let some target ← member (s.boundMember? ty stem type.referent) then return some target
  if s.aliasScope.isSome && written.any (fun n => (scope.alias? n).isSome) then
    let expanded ← liftM storage
    let heads ← liftM (receiverHeads expanded.spelling)
    if let some target ← select (heads.filter (!written.contains ·)) then
      return some target
  unless allowFree do return none
  if let some target ← findCall method then return some target
  let .ok receiver := storage | return none
  if let some target ← member (s.providerTarget? receiver.referent stem) then return some target
  if let .var param := receiver.referent then
    if let some why := s.unboundMember? param stem then return ← member (.error why)
  return none

def receiverTarget? [Monad m] [MonadLiftT (Except String) m] (s : Callables)
    (t : Token) (cursor : Cursor) (typeOf : String → m (Option String))
    (indexedType : Expr → m (Option String)) (findCall : String → m (Option String))
    (observe : Core.Ty → String → m Unit := fun _ _ => pure ()) : m (Option (Receiver × String)) := do
  let some (key,member,args) := qualifiedMember? t.text | return none
  let root :: fields := key.splitOn "." | return none
  let method := member ++ args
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
  let allowFree := !s.package.any (·.qualifier root) && !physicalName root t.text
  let some target ← s.methodTarget? cursor.path t.toSite ty method allowFree findCall observe | return none
  return some (⟨place,ty⟩,target)

end Vive.Surface.Frame.Callables
