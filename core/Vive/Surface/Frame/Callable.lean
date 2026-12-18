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

def hasUnbound (bindings : Core.TypeBindings.Env) (ty : Core.Ty) : Bool :=
  ty.anyTerm fun | .var p => (bindings.lookup p).isNone | _ => false

/-- Two spellings can denote the same scalar. Keep its first application. -/
private def AliasScope.refinesScalar (s : AliasScope) (params : List String) (old actual : Core.Ty) : Bool := Id.run do
  let .named n args := actual | return false
  if args.isEmpty && !AliasScope.hasArguments (some s) n then return false
  if old matches .named .. then
    if AliasScope.hasArguments (some s) old.spelling then return false
  let .ok scope := s.get | return false
  if let some (_,body) := scope.alias? n then
    if body == old && body.isScalar then return true
  let .ok t := scope.resolve params actual.spelling | return false
  return (t.isScalar || t matches .var _) && (t == old || (scope.resolve params old.spelling).toOption.any (· == t))

/-- A fixed operand supplies its type. An anonymous constructor needs
    a receiver. A decimal defaults to f64, a negative integer to i64,
    and other integer literals to word. -/
inductive Evidence where
  | typed | floating | signed | digits | contextual

structure OperandType where
  spelling? : Option String
  kind : Evidence := .typed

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

@[specialize] def mapTypesM {m : Type → Type} [Monad m] (c : Callable) (typeOf : String → m String) : m Callable := do
  let entry ← c.frame.entry.mapM fun
    | .slot f => do pure (Source.Field.slot {f with type := ← f.type.mapM typeOf})
    | other => pure other
  let exitOf := fun (e : Source.Exit) => do
    let fields ← e.fields.mapM fun field => do
      let some (name, some ty) := Source.Signature.liveSlot? field | return field
      return name ++ ":" ++ (← typeOf ty)
    pure {e with fields}
  let ok ← exitOf c.frame.ok
  let err ← exitOf c.frame.err
  return {c with frame := {c.frame with entry, ok, err}}

def specialize (c : Callable) (args : List String)
    (name := (c.frame.member.map (·.name)).getD "call") : Except String Callable := do
  let bindings ← bindTypeArguments name c.typeParams args
  let c ← c.mapTypesM (specializeAnnotation bindings)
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
    Except String (Option (List String)) := do
  let some (impl,args) := c.implementation? associations receiver | return none
  let sub := impl.params.zip (args.map captured.spelling)
  let fixed := captured.under impl.params
  let types ← impl.args.mapM fun arg => specializeType sub (fixed.resolve arg)
  return some (captured.spelling receiver :: types)

/-- Bind the written prefix in the caller's scope. Distinguish the
    remaining parameters from names inside the supplied types. -/
def specializePrefix (c : Callable) (name : String) (args : List String)
    (associations : Associations) (captured : TypeNames) (resolve : String → Option Core.Ty) : Except String Callable := do
  if c.frame.member.isSome then
    if let some receiver := args.head?.bind resolve then
      if let some types ← c.associated? associations captured receiver then
        return ← c.specialize (args ++ types.drop args.length) name
  let rest := (c.typeParams.drop args.length).map ("#`type_" ++ ·)
  let resolved ← c.specialize (args ++ rest) name
  return {resolved with typeParams := rest}

/-- Slot matching cannot see parameters erased by transparent aliases.
    Keep only the prefix through the last such parameter. -/
def erasedPrefix (c : Callable) (aliases : Option AliasScope) : Nat := Id.run do
  let some deferred := aliases | return 0
  if c.typeParams.isEmpty || c.frame.member.isSome || deferred.erasing.get.isEmpty then return 0
  let names := c.frame.withTypes (c.frame.formals.filterMap ·)
  let possible := fun ty : String =>
    let head := Source.Targets.name ty
    head != ty && (deferred.erasing.get.contains (Core.TypeExpr.nominalKey head.trim) ||
      (ty.toSubstring.drop (head.length + 1)).contains '<')
  if c.typeParams.all names.contains || !names.any possible then return 0
  let .ok scope := deferred.get | return 0
  let .ok types := names.mapM fun ty => scope.resolve c.typeParams (unanchored ty) | return 0
  return (c.typeParams.reverse.dropWhile fun p => types.any fun t => t.anyTerm (· == .var p)).length

def completeTarget (args : List String) (target : String) :=
  if args.isEmpty then target else
    let start := if target.back == '>' then target.dropRight 1 ++ "," else target ++ "<"
    start ++ String.intercalate "," args ++ ">"

abbrev applied (c : Callable) := completeTarget c.inferred

private def bindInput (bindings : Core.TypeBindings.Env) (f a : Core.Ty)
    (aliases : Option AliasScope := none) (params : List String := []) : Core.TypeBindings.Env :=
  let a := if (f matches .ref _) && !(a matches .ref _) then .ref a else a
  Core.TypeBindings.gather (m := Id) (fun bs p ty =>
    -- The lexical query can preserve an open field in a compound
    -- argument. A slot needs a complete type from another input or result.
    if ty == .var openArgument || ty.anyTerm (· == .named openArgument []) then bs else
    match bs.lookup p with
    | none => (p,ty) :: bs
    | some old => if old != ty && aliases.any (·.refinesScalar params old ty) then (p,ty) :: bs else bs)
    bindings f a

/-- If slot matching selects different storage from an erased lexical
    argument, the worker and its result must use the same specialization. -/
private def preferSlots (c : Callable) (aliases : AliasScope) (scope : Core.TypeScope) (captured : TypeNames)
    (params : List String) (evidence : TypeEvidence)
    (known : Core.TypeBindings.Env) (complete : Bool) : Core.TypeBindings.Env := Id.run do
  let typeOf := c.frame.withTypes id
  let mut closed := none
  let mut chosen := []
  for (slot,actual) in evidence do
    unless complete || slot.live do continue
    let some raw := typeOf slot | continue
    let raw := unanchored raw
    let actual := unanchored actual
    if closed == some raw then continue
    let .ok f := scope.resolve c.typeParams raw | continue
    unless hasUnbound chosen f do
      closed := some raw
      continue
    let .ok a := scope.resolve params actual | continue
    for (p,t) in bindInput [] f a do
      if (chosen.lookup p).isSome then continue
      let some retained := known.lookup p | continue
      let same := fun x => x == t || (scope.resolve params (captured.spelling x)).toOption == some t
      let lexical : Option Core.Ty := if same retained then some retained else do
        let f ← (writtenType aliases.resolved c.typeParams raw).toOption
        let a ← (writtenType aliases.resolved params actual).toOption
        let a := if f matches .ref _ then aliases.asLoan scope a else a
        ((bindInput [] f a (some aliases) params).lookup p).filter same
      chosen := (p,lexical.getD t) :: chosen
  return chosen ++ known

/-- A structural match keeps the caller's spelling. If a constructor
    hides a parameter, resolve this pair before inspecting later evidence.
    Core checks every actual against the completed signature. -/
def inputBindings (c : Callable) (evidence defaults : TypeEvidence)
    (captured : TypeNames) (params : List String) (aliases : Option AliasScope)
    (complete : Bool) : Except String (Core.TypeBindings.Env × Bool) := do
  -- An interface receiver fixes associated types in the resolved scope.
  let scope : Core.TypeScope ← if c.frame.member.isSome then aliases.elim (pure {}) (·.get) else pure {}
  let deferred := if c.frame.member.isNone then aliases else none
  let read := deferred.elim scope.resolve fun s => writtenType s.resolved
  let typeOf := c.frame.withTypes id
  let mut bindings := []
  let mut erased := false
  let mut matched : Option (String × String) := none
  let mut filled := false
  for (formal,actual) in evidence ++ defaults do
    -- With all parameters fixed, only a written value can refine a scalar.
    if filled then
      unless c.mode formal matches .read | .value do continue
      let value := if actual.startsWith "ref<" then (actual.drop 4).dropRight 1 else actual
      unless AliasScope.hasArguments deferred value do continue
    let some declared := typeOf formal | continue
    if matched.any (fun (k,v) => k == declared && v == actual) then continue
    let .ok f := if c.typeParams.contains declared then .ok (.var declared)
      else read c.typeParams (unanchored declared) | continue
    let .ok a := read params (unanchored actual) | continue
    let a ← match f, a, deferred with
      | .ref _, .named .., some aliases => pure (aliases.asLoan (← aliases.get) a)
      | _, _, _ => pure a
    let mut bs := bindInput bindings f a deferred params
    if let some aliases := deferred then
      erased := erased || (!filled && !aliases.erasing.get.isEmpty && f.anyTerm fun
        | .named n _ => aliases.erasing.get.contains n
        | _ => false)
      -- A view of an aliased array borrows its element.
      let view ← match f, a.referent with
        | .view .., .named n _ => pure ((← aliases.get).alias? n).isSome
        | _, _ => pure false
      -- A parameter with fixed storage can still inherit a written
      -- scalar application through this input's transparent aliases.
      let openPair := !bindings.isEmpty && !aliases.erasing.get.isEmpty &&
        !(f matches .var _) && hasUnbound (bindInput [] f a) f
      if view || openPair || hasUnbound bs f then
        let expanded ← aliases.get
        let .ok target := expanded.resolve c.typeParams (unanchored declared) | continue
        let .ok stored := expanded.resolve params (unanchored actual) | continue
        if view then bs := bindings
        if let some (expected,value) := aliases.inputs? expanded target f a then
          bs := bindInput bs expected value deferred params
        bs := bs ++ bindInput [] target stored
    if erased then matched := some (declared,actual)
    bindings := bs
    if !filled && c.typeParams.all (fun n => (bs.lookup n).isSome) then
      unless deferred.any (fun s => !s.erasing.get.isEmpty) do break
      filled := true
  if let some aliases := deferred then
    if erased then
      bindings := c.preferSlots aliases (← aliases.get) captured params evidence bindings complete
  return (bindings,erased)

/-- The argument list retains declaration order. A receiver can
    select an interface implementation and its associated types. -/
def inferArguments (c : Callable) (evidence defaults : TypeEvidence)
    (associations : Associations) (captured : TypeNames) (params : List String)
    (aliases : Option AliasScope) (complete : Bool) :
    Except String (Callable × List (String × String) × Bool) := do
  let (bindings,erased) ← c.inputBindings evidence defaults captured params aliases complete
  if c.frame.member.isSome then
    if let some receiver := bindings.lookup "Self" then
      if let some types ← c.associated? associations captured receiver then
        return (← c.specialize types,[],false)
  let typeParams := c.typeParams.filter fun n => (bindings.lookup n).isNone
  let args := c.typeParams.filterMap fun n => (bindings.lookup n).map fun t => (n,captured.spelling t)
  return ({c with typeParams},args,erased)

def inferStorage (c : Callable) (evidence defaults : TypeEvidence)
    (associations : Associations) (captured : TypeNames) (params : List String)
    (aliases : Option AliasScope) (complete allTypes : Bool) : Except String Callable := do
  if c.typeParams.isEmpty then return c
  let (proc,args,erased) ← c.inferArguments evidence defaults associations captured params aliases complete
  if args.isEmpty then return proc
  let resolved ← proc.mapTypesM (specializeAnnotation args)
  let inferred := if !proc.typeParams.isEmpty then [] else
    if allTypes then args.map Prod.snd else if erased then (args.take (c.erasedPrefix aliases)).map Prod.snd else []
  return {resolved with inferred}

end Callable

end Vive.Surface.Frame
