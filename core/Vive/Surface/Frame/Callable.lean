-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Aliases
import Vive.Core.IR.TypeTraversal
import Vive.Core.TypeBindings
import Vive.Source.Signature.ResultTypes
import Vive.Source.Syntax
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
  instance? : Option Nat := none
  typeParams : List String
  lexical : Bool := false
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

/-- Open the outer loan, following identity aliases. Keep the caller's
    arguments inside the referent so they can determine later calls. -/
def lexicalLoan? (scope : Core.TypeScope) : Core.Ty → Option Core.Ty
  | t@(.ref _) => some t
  | .named n args => match scope.alias? n with
    | some (ps, t@(.ref _)) => some (t.subst (ps.zip args))
    | some (ps, .var p) => ((ps.zip (args.map (lexicalLoan? scope))).lookup p).join
    | _ => none
  | _ => none

/-- Index only aliases whose resolved body drops a type parameter. -/
structure AliasScope where
  resolved : Thunk (Except String Core.TypeScope)
  erasing : Thunk (Std.HashSet String) := Thunk.mk fun _ => resolved.get.toOption.elim {} fun scope =>
    scope.foldAliases (fun ns name (ps,ty) =>
      if ps.any (fun p => !ty.anyTerm (· == .var p)) then ns.insert name else ns) {}

abbrev AliasScope.get (s : AliasScope) := s.resolved.get

abbrev TypeEvidence := Array (Source.Formal × String)

namespace Callable

private def declarationError (origin : Source.Line) (code message : String) : Except String α :=
  failAt (origin.file.getD "<source>") (Site.atPosition origin.number origin.column) code message

def checkName (origin : Source.Line) (name : String) : Except String Unit := do
  if let .error reason := Core.checkProcedureName name then declarationError origin "S_NAME" reason

def ofProcedure (origin : Source.Line) (proc : Source.Procedure) : Except String (String × Callable) := do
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
  c.frame.logical.elim (c.frame.err.inheritEntry && c.frame.err.fields.isEmpty) fun m =>
    if m.consumed.names.isEmpty then m.failure.isEmpty else
      let restored := Std.HashSet.ofList m.failure
      m.consumed.names.length == restored.size && m.consumed.names.all restored.contains

/-- An invalid selection cannot supply a fresh value. It can dispose
    taken inputs or return them at the same positions. -/
def preflightRefusal (c : Callable) : Bool :=
  c.frame.logical.any fun m =>
    m.failure.all m.consumed.contains

def editorExit (c : Callable) (inputs : List Source.Formal) (ok := true) : Source.Exit :=
  let logical := c.frame.logical.get!
  let results := if ok then logical.success else logical.failure
  if !ok && c.retainsOnRefusal then ⟨true,[]⟩
  else if logical.consumed.names.isEmpty then ⟨true,results⟩ else
    let kept := inputs.filterMap fun f => if f.live && !logical.consumed.contains f.name then some f.name else none
    ⟨false,kept ++ results⟩

@[specialize] def mapTypesM {m : Type → Type} [Monad m] (c : Callable) (typeOf : String → m String) : m Callable := do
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
  return {c with frame := {c.frame with entry, ok, err}}

def specialize (c : Callable) (args : List String)
    (name := (c.frame.member.map (·.name)).getD "call") : Except String Callable := do
  let bindings ← bindTypeArguments name c.typeParams args
  let c ← c.mapTypesM (specializeAnnotation bindings)
  return {c with typeParams := []}

def memberKey (c : Callable) (receiver : String) : AssociationKey :=
  ⟨c.modulePath,c.frame.member.get!.protocol,receiver⟩

private def associated? (c : Callable) (associations : Associations) (captured : TypeNames) (receiver : Core.Ty) :
    Except String (Option (List String)) := do
  let find := fun t => associations.entries[c.memberKey t]?
  let key := Associations.receiverKey receiver
  let (name,args) := match receiver with
    | .named n args => (Core.TypeExpr.nominalKey n,args)
    | _ => (key,[])
  let some impl := find key <|> find name | return none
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

private def bindInput (bindings : Core.TypeBindings.Env) (f a : Core.Ty) :=
  let a := if (f matches .ref _) && !(a matches .ref _) then .ref a else a
  (Core.TypeBindings.collect bindings f a).toOption.getD bindings

/-- If slot matching selects different storage from an erased lexical
    argument, the worker and its result must use the same specialization. -/
private def preferSlots (c : Callable) (scope : Core.TypeScope) (captured : TypeNames)
    (params : List String) (evidence : TypeEvidence)
    (known : Core.TypeBindings.Env) (complete : Bool) : Core.TypeBindings.Env := Id.run do
  let typeOf := c.frame.withTypes id
  let mut chosen := []
  for (slot,actual) in evidence do
    unless complete || slot.live do continue
    let some raw := typeOf slot | continue
    let raw := unanchored raw
    let actual := unanchored actual
    let .ok f := scope.resolve c.typeParams raw | continue
    let .ok a := scope.resolve params actual | continue
    for (p,t) in bindInput [] f a do
      if (chosen.lookup p).isSome then continue
      let some retained := known.lookup p | continue
      let same := fun x => x == t || (scope.resolve params (captured.spelling x)).toOption == some t
      let lexical : Option Core.Ty := if same retained then some retained else do
        let f ← (({} : Core.TypeScope).resolve c.typeParams raw).toOption
        let a ← (({} : Core.TypeScope).resolve params actual).toOption
        let a := if f matches .ref (.var _) then (lexicalLoan? scope a).getD a else a
        ((bindInput [] f a).lookup p).filter same
      chosen := (p,lexical.getD t) :: chosen
  return chosen ++ known

/-- A structural match keeps the caller's spelling. If a constructor
    hides a parameter, resolve this pair before inspecting later evidence.
    Core checks every actual against the completed signature. -/
def inferStorage (c : Callable) (evidence defaults : TypeEvidence)
    (associations : Associations) (captured : TypeNames) (params : List String)
    (aliases : Option AliasScope) (complete : Bool) : Except String Callable := do
  if c.typeParams.isEmpty then return c
  -- An interface receiver fixes associated types in the resolved scope.
  let scope : Core.TypeScope ← if c.frame.member.isSome then aliases.elim (pure {}) (·.get) else pure {}
  let deferred := if c.frame.member.isNone then aliases else none
  let typeOf := c.frame.withTypes id
  let mut bindings := []
  let mut erased := false
  for (formal,actual) in evidence ++ defaults do
    let some declared := typeOf formal | continue
    let .ok f := if c.typeParams.contains declared then .ok (.var declared)
      else scope.resolve c.typeParams (unanchored declared) | continue
    let .ok a := scope.resolve params (unanchored actual) | continue
    let a ← match f, a, deferred with
      | .ref (.var _), .named .., some aliases => pure ((lexicalLoan? (← aliases.get) a).getD a)
      | _, _, _ => pure a
    let mut bs := bindInput bindings f a
    if let some aliases := deferred then
      erased := erased || (!aliases.erasing.get.isEmpty && f.anyTerm fun
        | .named n _ => aliases.erasing.get.contains n
        | _ => false)
      -- A view of an aliased array borrows its element.
      let view ← match f, a.referent with
        | .view .., .named n _ => pure ((← aliases.get).alias? n).isSome
        | _, _ => pure false
      if view || f.anyTerm (fun | .var n => (bs.lookup n).isNone | _ => false) then
        let expanded ← aliases.get
        let .ok f := expanded.resolve c.typeParams (unanchored declared) | continue
        let .ok a := expanded.resolve params (unanchored actual) | continue
        bs := (if view then bindings else bs) ++ bindInput [] f a
    bindings := bs
    if c.typeParams.all (fun n => (bs.lookup n).isSome) then break
  if c.frame.member.isSome then
    if let some receiver := bindings.lookup "Self" then
      if let some types ← c.associated? associations captured receiver then return ← c.specialize types
  if erased then
    if let some scope := deferred.bind (·.get.toOption) then
      bindings := c.preferSlots scope captured params evidence bindings complete
  let types := c.typeParams.map fun n => (bindings.lookup n).elim n captured.spelling
  let resolved ← c.specialize types
  let typeParams := c.typeParams.filter (fun n => (bindings.lookup n).isNone)
  let inferred := if typeParams.isEmpty && erased then types.take (c.erasedPrefix deferred) else []
  return {resolved with typeParams, inferred}

end Callable

end Vive.Surface.Frame
