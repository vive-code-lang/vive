-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.AliasScope
import Vive.Core.TypeBindings
import Vive.Source.Signature.ResultTypes
import Vive.Source.Syntax
import Vive.Surface.Frame.Origins
import Vive.Surface.Frame.TypeAnnotation
import Vive.Surface.Frame.TypeNames
import Vive.Surface.Token

namespace Vive.Surface.Frame

/-- A relay only lends a value. The final callee makes the private copy. -/
def relaySlot (f : Source.Formal) : Source.Field :=
  .slot (if f.byValue then {f with mode := .read} else f)

inductive CallMode where
  | read | edit | take | value | output | frame
  deriving BEq, Inhabited

/-- A capture needs the strongest access requested in the worker. -/
@[inline] def CallMode.merged (previous : Option CallMode) (mode : CallMode) :=
  if mode == .take || previous == some .take then CallMode.take
  else if mode == .edit || previous == some .edit then .edit else .read

def CallMode.captured (mode : CallMode) (name : String) (type : Option String) : Source.Formal :=
  {name,type,live := true,mode := if mode == .read then .read else if mode == .edit then .edit else .place}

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
  instance? : Option FamilyInstance := none
  typeParams : List String
  lexical : Bool := false
  qualifier : String := ""
  frame : Source.Signature
  declaredBounds : List (Core.TypeBound × String) := []
  binders : List (String × Site) := []
  inferred : List String := []
  deriving Inhabited

/-- The receiver fixes these arguments, in the interface's declaration order. -/
structure AssociatedTypes where
  args : List String
  params : List String := []
  bound : Bool := false
  deriving Inhabited

/-- The declaring file and protocol fix the identity behind a local alias. -/
structure AssociationKey where
  file : Option String
  protocol : String
  receiver : String
  deriving BEq, Hashable, Inhabited

/-- Implementations supply type arguments. A dynamic descriptor or typed closure
    also designates one interface for receiver calls. -/
structure Associations where
  entries : Std.HashMap AssociationKey AssociatedTypes := {}
  bound : Std.HashMap (String × String) String := {}
  deriving Inhabited

/-- Only concrete types can match an exact implementation. A generic
    receiver with known constructor can still match that constructor. -/
def Associations.receiverKey (receiver : Core.Ty) :=
  receiver.spell {nominal := Core.TypeExpr.nominalKey,parameter := (Core.TypeExpr.parameterPrefix ++ ·)}

def Associations.insert (a : Associations) (key : AssociationKey) (types : AssociatedTypes)
    (methods : List (String × String) := []) : Associations :=
  let bound := methods.foldl (fun ns (m,target) => ns.insert (key.receiver,m) target) a.bound
  ⟨a.entries.insert key types, bound⟩

def Associations.combine (a more : Associations) : Associations :=
  ⟨a.entries.insertMany more.entries, a.bound.insertMany more.bound⟩

abbrev TypeEvidence := Array (Source.Formal × String)

/-- A fixed operand supplies its type. An anonymous constructor needs
    a receiver. A decimal defaults to f64, a negative integer to i64,
    and other integer literals to word. -/
inductive Evidence where
  | typed | floating | signed | digits | contextual

structure OperandType where
  spelling? : Option String
  kind : Evidence := .typed

/-- The same producer can leave fields open, default literal fields,
    or settle typed fields using an ordinary read. -/
structure WrittenQuery where
  expected : Option String
  defaults : Bool
  hasValueType : Bool
  deriving BEq, Hashable

-- No source name has this spelling. An incompletely inferred
-- constructor can still supply its other arguments.
def openArgument := "#`open"

namespace Callable

private def declarationError (origin : Source.Line) (code message : String) : Except String α :=
  failAt (origin.file.getD "<source>") (Site.atPosition origin.number origin.column) code message

def checkName (origin : Source.Line) (name : String) : Except String Unit := do
  if let .error reason := Core.checkProcedureName name then declarationError origin "S_NAME" reason

def ofProcedure (origin : Source.Line) (proc : Source.Procedure) :
    Except String (String × Callable) := do
  let d ← match Core.declaredProc proc.name with
    | .ok d => pure d
    | .error reason => declarationError origin "S_TYPE" reason
  checkName origin d.name
  return (d.name, {modulePath := origin.file,origin,typeParams := d.params,frame := proc.frame,declaredBounds := d.bounds})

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

/-- A grant has no storage position. A named frame has one until expansion. -/
def storageRoles (c : Callable) := c.frame.entry.filter fun f => !(f matches .capability _)

def inputs (c : Callable) := c.frame.entry.filterMap fun
  | .slot f => if f.live then some f else none
  | _ => none

/-- Logical results follow source order, including returned taken inputs.
    Physical results expose newly live places in frame order. -/
def results (c : Callable) (success : Bool) (types? : Option (Source.Formal → Option String) := none) : List Source.Formal :=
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
    if exit_.fields.isEmpty then [] else
      -- Specialize the whole traversal to keep the type index outside the slot loop.
      let collect := fun (typeOf : Source.Formal → Option String) =>
        let earlier := !success && !c.frame.ok.fields.isEmpty
        let named := Std.HashMap.ofList (exit_.fields.filterMap Source.Signature.liveSlot?)
        c.frame.entry.filterMap fun
          | .slot f => do
            if f.live then none else
            let written ← named[f.name]?
            some {f with type := Source.Signature.exitType typeOf earlier f written}
          | _ => none
      match types? with
      | none => c.frame.withTypes collect
      | some lookup => collect lookup

def successResults (c : Callable) := c.results true

def failureResults (c : Callable) := c.results false

/-- A projected window and the call can share a refusal edge when
    the callee keeps the caller's entry mask. -/
def retainsOnRefusal (c : Callable) : Bool :=
  let e := c.frame.err
  if e.inheritEntry then e.fields.isEmpty else
    e.withLive fun returned => c.frame.entry.all fun
      | .slot f => returned f == f.live
      | other => e.fields.contains other.entryToken

/-- A worker keeps its private resident and bound slots. A forwarded
    argument follows the callee’s two masks, including detached inputs. -/
def forwarded (c : Callable) : Analysis.NameIndex (Option (Bool × Bool)) :=
  let fields := Analysis.NameIndex.first Source.Formal.name c.frame.formals
  c.frame.ok.withLive fun yes => c.frame.err.withLive fun no =>
    ⟨fun name => (fields.get name).map fun f => (yes f,no f)⟩

/-- An invalid selection cannot supply a fresh value. -/
def preflightRefusal (c : Callable) : Bool :=
  c.frame.err.fields.isEmpty || c.frame.err.withLive fun no =>
    c.frame.formals.all fun f => f.live || !no f

def editorExits (c : Callable) (inputs : List Source.Formal) : Source.Exit × Source.Exit :=
  let ok := c.frame.ok
  let err := c.frame.err
  if ok.inheritEntry && err.inheritEntry then (ok,err) else
  let mask := c.forwarded
  let exit_ := fun (e : Source.Exit) (outcome : Bool × Bool → Bool) =>
    if e.inheritEntry then e else
      let places := inputs.filterMap fun f =>
        if (mask.get f.name).elim f.live outcome then some f.name else none
      let markers := e.fields.filter fun t => Source.hasMarker t '%' || Source.hasMarker t '@'
      { e with fields := places ++ markers }
  (exit_ ok Prod.fst,exit_ err Prod.snd)

@[inline] def mapTypes (c : Callable) (typeOf : String → String) : Callable :=
  let slot := fun field => match Source.Signature.liveSlot? field with
    | some (name,some ty) => name ++ ":" ++ typeOf ty
    | _ => field
  {c with frame := TypeNames.mapFrame c.frame typeOf slot}

def specialize (c : Callable) (args : List String)
    (name := (c.frame.member.map (·.name)).getD "call") : Except String Callable := do
  let bindings ← bindTypeArguments name c.typeParams args
  let c := c.mapTypes (TypeNames.substitute bindings)
  return {c with typeParams := []}

def memberKey (c : Callable) (receiver : String) : AssociationKey :=
  ⟨c.modulePath,c.frame.member.get!.protocol,receiver⟩

def implementation? (c : Callable) (associations : Associations) (receiver : Core.Ty) :
    Option (AssociatedTypes × List Core.Ty) := do
  let find := fun t => associations.entries[c.memberKey t]?
  let key := Associations.receiverKey receiver
  let (name,args) := match receiver with
    | .named n args => (Core.TypeExpr.nominalKey n,args)
    | _ => (key,[])
  return (← find key <|> find name, args)

private def associated? (c : Callable) (associations : Associations) (captured : TypeNames) (receiver : Core.Ty) :
    Option (List String) := do
  let (impl,args) ← c.implementation? associations receiver
  let sub := impl.params.zip (args.map captured.spelling)
  let fixed := captured.under impl.params
  let types := impl.args.map (TypeNames.substitute sub ∘ fixed.resolve)
  return captured.spelling receiver :: types

/-- Bind the written prefix in the caller's scope. Distinguish the
    remaining parameters from names inside the supplied types. -/
def specializePrefix (c : Callable) (name : String) (args : List String)
    (associations : Associations) (captured : TypeNames) (resolve : String → Option Core.Ty) : Except String Callable := do
  if c.frame.member.isSome then
    if let some receiver := args.head?.bind resolve then
      if let some types := c.associated? associations captured receiver then
        return ← c.specialize (args ++ types.drop args.length) name
  let rest := (c.typeParams.drop args.length).map ("#`type_" ++ ·)
  let resolved ← c.specialize (args ++ rest) name
  return {resolved with typeParams := rest}

def completeTarget (args : List String) (target : String) :=
  if args.isEmpty then target else
    let start := if target.back == '>' then target.dropRight 1 ++ "," else target ++ "<"
    start ++ String.intercalate "," args ++ ">"

abbrev applied (c : Callable) := completeTarget c.inferred

private def bindInput (bindings : Core.TypeBindings.Env) (f a : Core.Ty) : Core.TypeBindings.Env :=
  let a := if (f matches .ref _) && !(a matches .ref _) then .ref a else a
  Core.TypeBindings.gather (m := Id) (fun bs p ty =>
    -- The lexical query can preserve an open field in a compound
    -- argument. A slot needs a complete type from another input or result.
    if ty == .var openArgument || ty.anyTerm (· == .named openArgument []) then bs else
    if (bs.lookup p).isSome then bs else (p,ty) :: bs)
    bindings f a

/-- Match in declaration order after resolving both types in their binder scopes. -/
def inputBindings (c : Callable) (evidence defaults : TypeEvidence)
    (params : List String) (aliases : Option AliasScope) : Except String Core.TypeBindings.Env := do
  let scope : Core.TypeScope ← aliases.elim (pure {}) (·.get)
  let typeOf := c.frame.withTypes id
  let mut bindings := []
  for (formal,actual) in evidence ++ defaults do
    let some declared := typeOf formal | continue
    let .ok f := if c.typeParams.contains declared then .ok (.var declared)
      else scope.resolve c.typeParams (unanchored declared) | continue
    let .ok a := scope.resolve params (unanchored actual) | continue
    bindings := bindInput bindings f a
    if c.typeParams.all (fun n => (bindings.lookup n).isSome) then break
  return bindings

/-- The argument list retains declaration order. A receiver can
    select an interface implementation and its associated types. -/
def inferArguments (c : Callable) (evidence defaults : TypeEvidence)
    (associations : Associations) (captured : TypeNames) (params : List String)
    (aliases : Option AliasScope) :
    Except String (Callable × List (String × String)) := do
  let bindings ← c.inputBindings evidence defaults params aliases
  if c.frame.member.isSome then
    if let some receiver := bindings.lookup "Self" then
      if let some types := c.associated? associations captured receiver then
        return (← c.specialize types,[])
  let typeParams := c.typeParams.filter fun n => (bindings.lookup n).isNone
  let args := c.typeParams.filterMap fun n => (bindings.lookup n).map fun t => (n,captured.spelling t)
  return ({c with typeParams},args)

def inferStorage (c : Callable) (evidence defaults : TypeEvidence)
    (associations : Associations) (captured : TypeNames) (params : List String)
    (aliases : Option AliasScope) (allTypes : Bool) : Except String Callable := do
  if c.typeParams.isEmpty then return c
  let (proc,args) ← c.inferArguments evidence defaults associations captured params aliases
  if args.isEmpty then return proc
  let resolved := proc.mapTypes (TypeNames.substitute args)
  let inferred := if allTypes && proc.typeParams.isEmpty then args.map Prod.snd else []
  return {resolved with inferred}

end Callable

end Vive.Surface.Frame
