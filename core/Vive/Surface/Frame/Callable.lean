-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Projection
import Vive.Core.TypeBindings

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
  | ordered (types : List String) (params : List String := [])
  deriving Inhabited

inductive AssociationKey where
  | group (name receiver : String)
  | method (origin : Option String) (protocol name receiver : String)
  deriving BEq, Hashable, Inhabited

/-- The forward map infers type arguments. The reverse index gives a
    receiver only its own protocols, even when many declare the same method. -/
structure Associations where
  entries : Std.HashMap AssociationKey AssociatedTypes := {}
  protocols : Std.HashMap String (Std.HashSet String) := {}
  deriving Inhabited

def AssociationKey.domain : AssociationKey → String × String
  | .group name r => (r,(name.splitOn ".").getLast!)
  | .method _ name _ r => (r,name)

def Associations.insert (a : Associations) (key : AssociationKey) (types : AssociatedTypes) : Associations :=
  let d := key.domain
  let protocols := a.protocols.alter d.1 fun prior => some ((prior.getD {}).insert d.2)
  ⟨a.entries.insert key types, protocols⟩

def Associations.combine (a more : Associations) : Associations :=
  more.entries.fold (fun acc k v => acc.insert k v) a

def Associations.isEmpty (a : Associations) := a.entries.isEmpty

/-- A method or interface name may be qualified by a package alias. Only
    the type arguments follow Core's nominal application grammar. -/
def qualifiedApplication (target : String) : Except String (String × List String) := do
  let name := (target.splitOn "<").head!
  let (_,args) ← Core.typeApplication ("call" ++ target.drop name.length)
  return (name,args)

def defaultLiteral (site : Site) (n : Int) :=
  let e := Expr.literal (site.token (toString n.natAbs)) n.natAbs
  if n < 0 then Expr.unary (site.token "-") e else e

namespace Callable

def ofProcedure (origin : Source.Line) (proc : Source.Procedure) : Except String (String × Callable) := do
  let d ← Core.declaredProc proc.name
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
  else if f.byValue then .value
  else match c.frame.logical with
    | none => .frame
    | some m =>
      if m.edits.contains f.name then .edit
      else if m.consumed.contains f.name then .take
      else .read

/-- A physical frame lends each live place. An opaque method can
    modify that place through its selected implementation. -/
def captureMode (c : Callable) (f : Source.Formal) :=
  match c.mode f with
  | .frame => CallMode.edit
  | other => other

def inputs (c : Callable) := c.frame.formals.filter (·.live)

/-- Supply a missing suffix after ordinary positional inputs. A complete
    call or a declaration with no defaults has nothing to expand. -/
def defaultInputs (c : Callable) (site : Site) (count : Nat) : List Expr := Id.run do
  let some defaults := c.frame.logical.bind (·.defaults?) | return []
  let missing := c.inputs.length - count
  if missing > defaults.length then return []
  return (defaults.drop (defaults.length - missing)).map fun (_,n) => defaultLiteral site n

/-- Logical results follow source order, including returned taken inputs.
    Physical results expose newly live places in frame order. -/
private def results (c : Callable) (success : Bool) : List Source.Formal :=
  match c.frame.logical with
  | some m =>
    let named := Std.HashMap.ofList (c.frame.formals.map fun f => (f.name, f))
    (if success then m.success else m.failure).filterMap fun name => named[name]?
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

/-- A total conversion of the delivered result at the caller. -/
inductive Promotion
  | integer (domain : Core.IntDomain)
  | boolWord

/-- Use the types of the resolved places. A type parameter can have the
    same spelling as an alias in the caller. A taken input or an output
    returned on refusal keeps its declared place on both exits. -/
@[inline] def resultPromotion? {m : Type → Type} [Monad m] (c : Callable) (shapes : RecordShapes)
    (typeOf : String → m (Option String)) (src : String) (dst hint : Option String) :
    m (Option (String × Promotion)) := do
  if dst == some src then return none
  let some exits := c.frame.logical | return none
  let [n] := exits.success | return none
  if exits.consumed.contains n || exits.failure.contains n then return none
  let some target ← dst.elim (pure hint) typeOf | return none
  let some actual ← typeOf src | return none
  if actual == target then return none
  if shapes.boolean actual && shapes.isWord target then return some (target, .boolWord)
  return (shapes.widening? actual target).map fun domain => (target, .integer domain)

/-- Index selection can refuse before the call. Its refusal frame
    must therefore match the callee's, including any returned owners. -/
def retainsOnRefusal (c : Callable) : Bool :=
  c.frame.logical.any fun m =>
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

def specialize (c : Callable) (args : List String) : Except String Callable := do
  unless args.length == c.typeParams.length do throw "wrong number of call type arguments"
  let bindings := c.typeParams.zip args
  let typeOf := fun (ty : String) => do
    let parts := ty.splitOn "@"
    let actual ← specializeType bindings parts.head!
    pure (String.intercalate "@" (actual :: parts.tail!))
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
    | .ordered fields params => (fields,params)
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
    let .ok f := scope.resolve c.typeParams (declared.splitOn "@").head! | continue
    let .ok a := scope.resolve params (actual.splitOn "@").head! | continue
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

/-- Rename sources without changing alternatives or simultaneous loans. -/
def mapAnchors (spelling : String) (root : String → String) : String := Id.run do
  let [head,roots] := spelling.splitOn "@" | return spelling
  let mapped := (roots.splitOn "&").map fun group => String.intercalate "|" ((group.splitOn "|").map root)
  return head ++ "@" ++ String.intercalate "&" mapped

/-- A forwarded place can be a field of the borrowing root. -/
def reanchor (spelling : String) (actual : String → String) : String :=
  mapAnchors spelling fun n => ((actual n).splitOn ".").head!

end Vive.Surface.Frame
