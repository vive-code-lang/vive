-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Aliases
import Vive.Core.TypeBindings
import Vive.Source.Syntax
import Vive.Surface.Frame.TypeAnnotation

namespace Vive.Surface.Frame

inductive CallMode where
  | read | edit | take | value | output | frame
  deriving BEq, Inhabited

def CallMode.argument : CallMode → String
  | .edit => "edit"
  | .take => "move"
  | _ => ""

def CallMode.parameter : CallMode → String
  | .value => "val"
  | .output => "?"
  | .take => "take"
  | mode => mode.argument

/-- The source contract follows the procedure through name resolution and
    specialization. Body elaboration and signature inspection use this view. -/
structure Callable where
  modulePath : Option String
  origin : Source.Line
  typeParams : List String
  frame : Source.Signature
  deriving Inhabited

/-- An impl names its associated types, while a dynamic receiver fixes
    them in declaration order. These are lexical hints for temporary storage.
    Core resolves the nominal receiver and checks the complete tuple. -/
inductive AssociatedTypes where
  | named (bindings : List (String × String)) (params : List String := [])
  | ordered (types : List String) (params : List String := []) (bound : Bool := false)
  deriving Inhabited

inductive AssociationKey where
  | group (name receiver : String)
  | method (origin : Option String) (protocol name receiver : String)
  deriving BEq, Hashable, Inhabited

/-- Implementations supply type arguments. A dynamic descriptor or typed closure
    also designates one interface for receiver calls. -/
structure Associations where
  entries : Std.HashMap AssociationKey AssociatedTypes := {}
  bound : Std.HashMap String AssociationKey := {}
  deriving Inhabited

def AssociationKey.receiver : AssociationKey → String
  | .group _ receiver | .method _ _ _ receiver => receiver

def Associations.insert (a : Associations) (key : AssociationKey) (types : AssociatedTypes) : Associations :=
  let bound := if types matches .ordered _ _ true then a.bound.insert key.receiver key else a.bound
  ⟨a.entries.insert key types, bound⟩

def Associations.combine (a more : Associations) : Associations :=
  more.entries.fold (fun acc k v => acc.insert k v) a

def Associations.isEmpty (a : Associations) := a.entries.isEmpty

namespace Callable

/-- Built-in numeric type names always denote conversions in call position.
    A user-defined type alias still participates in ordinary lookup. -/
def primitiveConversion (name : String) :=
  name != "bool" && (Core.TypeExpr.builtinAtom name).any (·.isScalar)

def checkName (origin : Source.Line) (name : String) : Except String Unit := do
  if primitiveConversion name then
    origin.problem s!"'{name}' names a primitive numeric conversion. Rename the function."

def ofProcedure (origin : Source.Line) (proc : Source.Procedure) : Except String (String × Callable) := do
  let d ← Core.declaredProc proc.name
  checkName origin d.name
  return (d.name, ⟨origin.file, origin, d.params, proc.frame⟩)

/-- A physical body embedded in a scalar module can be parsed before the
    module's names and inferred signatures are available. Expression calls
    require one fresh word there. The later linker checks the target against
    the caller's input slots and both exits. -/
def valueFrame (arity : Nat) : Callable :=
  let args := (List.range arity).map fun i =>
    Source.Field.slot {name := s!"arg{i}",type := none,live := true}
  let out := Source.Field.slot {name := "result",type := some "word",live := false}
  let frame : Source.Signature := {entry := args ++ [out],ok := ⟨true,["result"]⟩,err := ⟨true,[]⟩}
  {modulePath := none,origin := default,typeParams := [],frame}

def logical (c : Callable) := c.frame.logical.isSome

def mode (c : Callable) (f : Source.Formal) : CallMode :=
  if !f.live then .output
  else match f.mode with
    | .value => .value
    | .edit => .edit
    | .read => .read
    | .place => match c.frame.logical with
      | none => .frame
      | some m => if m.consumed.contains f.name then .take else .read

/-- A physical frame lends each live place. An opaque method can
    modify that place through its selected implementation. -/
def captureMode (c : Callable) (f : Source.Formal) :=
  match c.mode f with
  | .frame => CallMode.edit
  | other => other

def inputs (c : Callable) := c.frame.formals.filter (·.live)

/-- Logical results follow source order, including returned taken inputs.
    Physical results expose newly live places in frame order. -/
private def results (c : Callable) (success : Bool) : List Source.Formal :=
  match c.frame.logical with
  | some m =>
    match if success then m.success else m.failure with
    | [] => []
    | [name] =>
      (c.frame.entry.findSome? fun
        | .slot f => if f.name == name then some f else none
        | _ => none).toList
    | names =>
      let named := Std.HashMap.ofList (c.frame.formals.map fun f => (f.name,f))
      names.filterMap fun name => named[name]?
  | none =>
    let exit_ := if success then c.frame.ok else c.frame.err
    let named := Std.HashMap.ofList <| exit_.fields.map fun field =>
      let parts := field.splitOn ":"
      (parts.head!, parts[1]?)
    c.frame.formals.filterMap fun f => do
      if f.live then none else
      let type ← named[f.name]?
      if type == some "vacant" then none else
      some {f with type := type <|> f.type}

def successResults (c : Callable) := c.results true

def failureResults (c : Callable) := c.results false

/-- Index selection can refuse before the call. Its refusal frame
    must therefore match the callee's, including any returned owners. -/
def retainsOnRefusal (c : Callable) : Bool :=
  c.frame.logical.elim (c.frame.err.inheritEntry && c.frame.err.fields.isEmpty) fun m =>
    if m.consumed.isEmpty then m.failure.isEmpty else
      let restored := Std.HashSet.ofList m.failure
      m.consumed.length == restored.size && m.consumed.all restored.contains

/-- An invalid selection cannot supply a fresh value. It can dispose
    taken inputs or return them at the same positions. -/
def preflightRefusal (c : Callable) : Bool :=
  c.frame.logical.any fun m =>
    m.failure.isEmpty || m.failure.all (Std.HashSet.ofList m.consumed).contains

def editorExit (c : Callable) (inputs : List Source.Formal) (ok := true) : Source.Exit :=
  let logical := c.frame.logical.get!
  let results := if ok then logical.success else logical.failure
  if !ok && c.retainsOnRefusal then ⟨true,[]⟩
  else if logical.consumed.isEmpty then ⟨true,results⟩ else
    let moved := Std.HashSet.ofList logical.consumed
    let kept := inputs.filterMap fun f => if f.live && !moved.contains f.name then some f.name else none
    ⟨false,kept ++ results⟩

def specialize (c : Callable) (args : List String)
    (name := (c.frame.member.map (·.name)).getD "call") : Except String Callable := do
  let typeOf := specializeAnnotation (← bindTypeArguments name c.typeParams args)
  let entry ← c.frame.entry.mapM fun
    | .slot f => do pure (Source.Field.slot {f with type := ← f.type.mapM typeOf})
    | other => pure other
  let exitOf := fun (e : Source.Exit) => do
    let fields ← e.fields.mapM fun field => do
      let [name, ty] := field.splitOn ":" | return field
      return name ++ ":" ++ (← typeOf ty)
    pure {e with fields}
  let ok ← exitOf c.frame.ok
  let err ← exitOf c.frame.err
  return {c with typeParams := [], frame := {c.frame with entry, ok, err}}

def memberKey (c : Callable) (receiver : String) :=
  let id := c.frame.member.get!
  AssociationKey.method c.modulePath id.protocol id.name receiver

private def associated? (c : Callable) (associations : Associations) (receiver : Core.Ty) :
    Except String (Option (List String)) := do
  let some id := c.frame.member | return none
  let find := fun t => associations.entries[c.memberKey t]? <|> associations.entries[AssociationKey.group id.protocol t]?
  let (name,args) := match receiver with
    | .named n args => (n,args)
    | ty => (ty.spelling,[])
  let some impl := find receiver.spelling <|> find name | return none
  let (types,params) := match impl with
    | .named fields params => (c.typeParams.tail!.map (fun n => (fields.lookup n).getD n),params)
    | .ordered fields params _ => (fields,params)
  let sub := params.zip (args.map Core.Ty.spelling)
  return some (receiver.spelling :: (← types.mapM (specializeType sub)))

/-- Infer temporary storage using the same structural matching as checked
    calls. Nominal aliases can hide their constructors in source; Core checks
    consistency after resolving aliases and the complete set of actuals. -/
def inferStorage (c : Callable) (evidence : Array (Source.Formal × String))
    (associations : Associations) (scope : Core.TypeScope := {}) (params : List String := [])
    (unresolved : Option (Thunk (Except String Core.TypeScope)) := none) :
    Except String Callable := do
  if c.typeParams.isEmpty then return c
  let mut bindings := []
  for (formal,actual) in evidence do
    let some declared := formal.type <|> c.frame.resultType formal.name | continue
    let .ok f := scope.resolve c.typeParams (unanchored declared) | continue
    let .ok a := scope.resolve params (unanchored actual) | continue
    -- A nominal spelling may denote an array or buffer that lends its elements.
    if let (.view .., .named n _, some aliases) := (f,a.referent,unresolved) then
      if ((← aliases.get).alias? n).isSome then continue
    let a := if (f matches .ref _) && !(a matches .ref _) then .ref a else a
    if let .ok bs := Core.Check.inferCallBinding "" bindings f a then bindings := bs
  if c.frame.member.isSome then
    if let some receiver := bindings.lookup "Self" then
      if let some types ← c.associated? associations receiver then return ← c.specialize types
  let types := c.typeParams.map fun n => (bindings.lookup n).elim n Core.Ty.spelling
  let resolved ← c.specialize types
  return {resolved with typeParams := c.typeParams.filter (fun n => (bindings.lookup n).isNone)}

end Callable

end Vive.Surface.Frame
