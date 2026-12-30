-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Syntax.Cursor
import Vive.Surface.Spelling

/-! Select a method and receiver through the caller’s imports and type aliases. -/
namespace Vive.Surface.Frame.Callables

private def referenceMode (s : Callables) (f : Source.Formal) (actual : Option String) :=
  if f.type.any s.reborrows && !actual.any s.reborrows then "&" else ""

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

/-- A nominal declaration and its inherent procedure belong to the same owner.
    Package symbols can differ from the qualified names in the caller. -/
private def inherentTarget? (s : Callables) (scope : Option Source.FileExports)
    (name method : String) : Option String := do
  if s.fileScope.isSome then
    let owner? := do
      let members ← (← scope).inherent[name]?
      return Source.Targets.bound (← members[method]?)
    let target ← owner? <|> s.inherent?.bind (· name method)
    guard ((s.find? target).any (·.frame.member.isNone))
    return target
  let target := name ++ "_" ++ method
  let c ← s.find? target
  guard (c.frame.member.isNone && (s.typeOrigins.getD name []).any (·.file == c.modulePath))
  return target

/-- A provider issues a worker identity. A local directive uses its visible declaration. -/
def selectedMethod? (s : Callables) (scope : Option Source.FileExports) (stem : String) : Option String :=
  match scope with
  | some origin => origin.methods[stem]?.map Source.Targets.bound
  | none => s.methods[stem]?.map fun (n,_) => (s.memberTarget? n).getD n

def methodTarget? (s : Callables) (site : Site) (ty method : String) : Option String := do
  let stem := Source.Targets.name method
  let scope := s.scopeAt? site
  let target ← match s.selectedMethod? scope stem with
    | some target => some target
    | none => do
      let .named name _ := (← s.storageType? ty).referent | none
      let name := Core.TypeExpr.nominalKey name
      s.associated.bound[(name,stem)]? <|> s.inherentTarget? scope name stem
  return if stem == method then target else s.nominals.call (Source.Targets.withName method stem target)

/-- Only failed calls need to enumerate suggestions. Never use them for selection. -/
private def missingMethod (s : Callables) (ty stem : String) : String := Id.run do
  let reason := s!"no method '{stem}' selected for {TypeNames.storageName [] ty}."
  let choices := s.protocols.keys.filterMap fun owner => do
    let name := owner ++ "." ++ stem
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
  match s.methodTarget? site ty method with
  | some target => pure target
  | none => failAt path site "S_CALL" (s.missingMethod ty (Source.Targets.name method))

def writesBytes (s : Callables) (site : Site) (ty method : String) : Bool :=
  method == "write" && s.storageType? ty == some .mutbytes && (s.selectedMethod? (s.scopeAt? site) method).isNone

/-- Imports bind the authored root, not the private storage name assigned
    to a fragment local. A missing export cannot enable a receiver call. -/
def moduleQualifier (s : Callables) (t : Token) (root : String) : Bool :=
  let root := (t.privateSpelling? root).getD root
  match s.scopeAt? t.toSite with
  | some scope => scope.imports.contains root
  | none => s.fileScope.any (·.imports.contains root)

/-- Resolving a place records a capture. Only a receiver's write can read that place. -/
def byteWriter? [Monad m] (s : Callables) (t : Token)
    (place : String → m String) (typeOf : String → m (Option String)) : m (Option String) := do
  unless t.text.endsWith ".write" do return none
  let [root,_] := t.text.splitOn "." | return none
  if s.moduleQualifier t root then return none
  let dst ← place root
  let some ty ← typeOf dst | return none
  return if s.writesBytes t.selectorSite ty "write" then some dst else none

/-- Expand a method's receiver once using the same field selections
    for lexical inference and for the operand that will be evaluated. -/
def receiverPath? (s : Callables) (t : Token) (symbols : Option ValueNames) (base : Token → Expr) :
    Option (String × String × String × Expr) := do
  let (key,member,args) ← qualifiedMember? t.text
  let root :: fields := key.splitOn "." | none
  guard (!s.moduleQualifier t root)
  let start := base {t with text := root}
  let place := fields.foldl (fun e key => selectedField symbols e (t.toSite.token key)) start
  return (key,member,member ++ args,place)

def receiverTarget? [Monad m] [MonadLiftT (Except String) m] (s : Callables)
    (shapes : RecordShapes) (t : Token) (cursor : Cursor) (typeOf : String → m (Option String))
    (indexedType : Expr → m (Option String)) : m (Option (Receiver × String)) := do
  let some (key,member,method,place) := s.receiverPath? t cursor.values? cursor.placeExpr | return none
  let named ← typeOf (selectedPath cursor.values? key)
  let some ty ←
    if named.isNone && place.isIndexed then indexedType place else pure named
    | return none
  if s.writesBytes t.selectorSite ty method then return none
  let target ← liftM <| s.requireMethod cursor.path t.selectorSite ty method
  let name := (t.privateSpelling? key).getD key
  if let some family := (s.nominalsAt t.toSite).lookup? name then
    if ((shapes.lookup? family).bind (·.case? member)).isSome then
      let tag := spellName member
      let constructor := spellPlace name ++ "." ++ tag
      liftM <| failAt cursor.path t.toSite "S_CALL"
        s!"ambiguous '{constructor}'. Use '.{tag}(...)' in a typed destination for the case. For the method, rename the receiver and call 'value.{tag}(...)'."
  return some (⟨place,ty⟩,target)

end Vive.Surface.Frame.Callables
