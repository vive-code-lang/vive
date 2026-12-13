-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.StorageOps
import Vive.Std.Manifest
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Syntax.Cursor

/-! Select a method and receiver through the caller’s imports and type aliases. -/
namespace Vive.Surface.Frame.Callables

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

private def physicalName (root name : String) : Bool :=
  Vive.Std.Library.all.any (·.name == root) ||
    ["call","edit","lock","ranges","split","table","type"].contains root ||
    ((Core.reservedTypeName root || ["borrow","fp","int","read","select","value"].contains root) &&
      Source.StorageOp.isVerb (Source.Targets.name name))

/-- An explicit descriptor or closure binding names a single interface.
    Its visible aliases all refer to the same declaring file. -/
private def boundTarget? (s : Callables) (key : AssociationKey) (method : String) : Option String :=
  match key with
  | .group name _ => s.memberTarget? (name ++ "." ++ method)
  | .protocol origin protocol _ =>
    (s.interfaceNames protocol).findSome? fun alias => do
      let name ← s.memberTarget? (alias.qualifier ++ "." ++ method)
      let c ← s.find? name
      guard (c.modulePath == origin && c.frame.member.any (·.protocol == protocol))
      return name

/-- A nominal declaration and its inherent procedure belong to the same owner.
    Package symbols can differ from the qualified names in the caller. -/
private def inherentTarget? (s : Callables) (name method : String) : Option String := do
  if s.fileScope.isSome then
    let target ← s.inherent? name method
    guard ((s.find? target).any (·.frame.member.isNone))
    return target
  let owner := (s.package.bind (·.typeName? name)).getD name
  let target := owner ++ "_" ++ method
  let c ← s.find? target
  guard (c.frame.member.isNone && (s.typeOrigins.getD name []).any (·.file == c.modulePath))
  return target

/-- An explicit selection fixes the meaning of a method for the whole file.
    Otherwise resolve the receiver once, through aliases and its borrow. -/
def methodTarget? (s : Callables) (ty method : String) : Option String := do
  let stem := Source.Targets.name method
  let target ← match s.methods[stem]? with
    | some (n,_) => some ((s.memberTarget? n).getD n)
    | none => do
      let .named name _ := (← s.storageType? ty).referent | none
      if let some key := s.associated.bound[name]? then
        if let some target := s.boundTarget? key stem then return target
      s.inherentTarget? name stem
  return if stem == method then target else s.nominals.call (target ++ method.drop stem.length)

/-- Only failed calls need to enumerate suggestions. Never use them for selection. -/
private def missingMethod (s : Callables) (ty stem : String) : String := Id.run do
  let reason := s!"no method '{stem}' selected for {ty}."
  let aliases := s.memberNames (·.protocols.toList.flatMap Prod.snd)
  let choices := aliases.filterMap fun alias => do
    let name := alias.qualifier ++ "." ++ stem
    let target ← s.memberTarget? name
    let c ← s.find? target
    let first ← c.inputs.head?
    return (name,c.mode first,c.memberKey ty)
  if let (name,mode,key) :: more := choices then
    if more.all (·.2.2 == key) then
      let shortest := fun (x y : String) => if x.length ≤ y.length then x else y
      let name := more.foldl (fun n alias => shortest n alias.1) name
      if mode == .take then return s!"{reason} Call '{name}' and pass the receiver first with 'move'."
      return s!"{reason} Select 'methods {name}' or call '{name}' directly."
  return s!"{reason} Select a declaration with 'methods' or pass the receiver to the function directly."

def requireMethod (s : Callables) (path : String) (site : Site) (ty method : String) : Except String String :=
  match s.methodTarget? ty method with
  | some target => pure target
  | none => failAt path site "S_CALL" (s.missingMethod ty (Source.Targets.name method))

def writesBytes (s : Callables) (ty method : String) : Bool :=
  method == "write" && !s.methods.contains method && s.storageType? ty == some .mutbytes

def receiverTarget? [Monad m] [MonadLiftT (Except String) m] (s : Callables)
    (t : Token) (cursor : Cursor) (typeOf : String → m (Option String))
    (indexedType : Expr → m (Option String)) : m (Option (Receiver × String)) := do
  let some (key,member,args) := qualifiedMember? t.text | return none
  let root :: fields := key.splitOn "." | return none
  if s.fileScope.any (·.qualifiers.contains root) || s.package.any (·.qualifier root) || physicalName root t.text then return none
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
  if s.writesBytes ty method then return none
  let target ← liftM <| s.requireMethod cursor.path t.toSite ty method
  return some (⟨place,ty⟩,target)

end Vive.Surface.Frame.Callables
