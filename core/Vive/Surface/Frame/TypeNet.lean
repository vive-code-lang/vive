-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Surface.Frame.Numeric
import Vive.Surface.Frame.Callable
import Vive.Analysis.Postorder

namespace Vive.Surface.Frame.TypeNet
open Vive.Core

abbrev Key := Nat

abbrev Inputs := List (Option Key)

structure Application where
  head : Ty
  args : List Key := []

/-- A request can supply a new operand graph. Keep the snapshot as data,
    not a callback that could read the receiving graph's bindings. -/
structure NodeData (R : Type) where
  parent : Key := 0
  rank : Nat := 0
  ty : Option Application := none
  needs : List R := []
  typed : List Ty := []
  hints : List Ty := []
  integer : Bool := false
  computed : Bool := false
  negative : Bool := false
  fractional : Bool := false
  floatBound : Bool := false
  integerBound : Bool := false
  deriving Inhabited

structure GraphData (R : Type) where
  nodes : Array (NodeData R) := #[]
  pending : List (Key × Key × Bool) := []
  /-- Result parameters still exposed to an enclosing receiver. Only
      the discarded-expression projection records these keys. -/
  exposed : List Key := []
  /-- Anonymous singletons may be numeric conversions or constructors.
      Replay a numeric receiver only after the surrounding shape is known. -/
  conversions : List (Key × Key × Bool) := []
  /-- Only the receiving nominal identifies which roles a bare range
      supplied. Their independent workers must still agree with the
      selected field types after the receiver has been linked. -/
  deferredFields : Bool := false
  receiving : Bool := false
  fieldChecks : List (Key × (Ty -> Bool)) := []

inductive FieldOperand (R : Type) where
  | input (key : Key)
  | value (ty : Ty)
  | again (key : Key)
  | supplied (out : Key) (snapshot : GraphData R) (check : Option (Ty -> Bool))

inductive Request where
  | fields (arm : String) (values : Inputs)
      (forward : Inputs -> String -> Option (List String × List (Ty × FieldOperand Request)))
  | element (out : Key)
  | retained (numeric : Bool) (parts : List Request)

abbrev FieldValue := FieldOperand Request
abbrev FieldMap := String -> Option (List String × List (Ty × FieldValue))
abbrev Node := NodeData Request
abbrev Graph := GraphData Request

/-- An unsupported shape leaves the operand to ordinary type checking. -/
abbrev Build := StateT Graph Option
abbrev Producer := Build Key

private def node (key : Key) : Build Node := return (← get).nodes[key]!
private def write (key : Key) (v : Node) : Build Unit :=
  modify fun g => {g with nodes := g.nodes.set! key v}

private def create (n : Node) : Build Key := do
  let i := (← get).nodes.size
  modify fun g => {g with nodes := g.nodes.push {n with parent := i}}
  return i

def fresh : Build Key := create {}
def parameter (floatBound integerBound : Bool) : Build Key := create {floatBound,integerBound}
def floating : Build Key := create {fractional := true}
def number (negative := false) : Build Key := create {integer := true,negative}
private def application (head : Ty) (args : List Key) : Build Key := do
  create {ty := some {head,args}}

abbrev Bindings := Std.HashMap String Key

/-- Only the parameters of this application are flexible. A variable
    from the enclosing declaration stays rigid. -/
private def buildTerm (hint : Bool) (bindings : Bindings) (ty : Ty) : Build Key := do
  if hint && ty.isScalar then return ← create {hints := [ty]}
  match ty with
  | .var name => if let some key := bindings[name]? then return key else application ty []
  | .named name args => application (.named name []) (← args.mapM (buildTerm hint bindings))
  | other => match _h : other.inner? with
    | some child => application (other.withInner .word) [← buildTerm hint bindings child]
    | none => application other []
termination_by sizeOf ty
decreasing_by
  · decreasing_tactic
  · exact Ty.inner_lt _h

def term := buildTerm false

def known (ty : Ty) := term {} ty

/-- A typed value may widen when it initializes a fresh scalar slot. -/
def scalar (ty : Ty) : Build Key :=
  if ty.isScalar then create {typed := [ty]} else known ty

/-- A held scalar reference keeps its actual referent type. -/
def held (key : Key) : Build Key := do
  if let [t] := (← node key).typed then return ← known t
  return key

/-- A mixed scalar choice reads a lender before joining its value to its peers. -/
def scalarValue (build : Producer) : Producer := do
  let key ← build
  let some ⟨.ref _, [item]⟩ := (← node key).ty | return key
  return if (← node item).ty.all (fun x => x.head.isScalar || (x.head matches .var _)) then item else key

def link (x y : Key) (retained := false) : Build Unit := modify fun g => {g with pending := (x,y,retained) :: g.pending}

def windowElement? : Ty → Option Ty
  | .view _ t | .slice t | .named "mutslice" [t] => some t
  | .bytes | .packedBytes false _ => some .octet
  | _ => none

private def element (key : Key) : Build Key := do
  let out ← fresh
  link key (← create {needs := [.element out]})
  return out

/-- A choice lending two arrays needs a common element type. Its
    alternatives can have different extents. -/
def joinWindows (x y : Key) : Build Key := do
  let i ← element x
  link i (← element y)
  application (.slice .word) [i]

/-- A window borrows the producer's storage at its element type.
    Its count and owning shape stay local to the producer. -/
private def receive (ty : Ty) (source : Key) : Build (Ty × Key) := do
  let some t := windowElement? ty | return (ty,source)
  return (t,← element source)

def argument (bindings : Bindings) (formal : Ty) (value : Key) : Build Unit := do
  let (ty,src) ← receive formal value
  link (← term bindings ty) src

/-- A receiving type can supply missing arguments. A worker's own inputs
    determine the other arguments before conversion at the use site. -/
def destination (key : Key) (hint : Ty) : Build Unit := do
  let (hint,key) ← receive hint key
  link key (← buildTerm true {} hint)

/-- Unions by rank bound parent depth. The same lookup works on a
    shared worker snapshot without rewriting its nodes. -/
private def leader (nodes : Array Node) (i : Key) : Key :=
  let j := nodes[i]!.parent
  if j == i then i else leader nodes j
partial_fixpoint

@[inline] private def root (i : Key) : Build Key := return leader (← get).nodes i

def construct (arm : String) (fields : Inputs) (forward : Inputs → FieldMap) (deferredFields := false) : Build Key := do
  if deferredFields then modify fun g => {g with deferredFields := true}
  create {needs := [.fields arm fields forward]}

private def Request.rename (key : Key -> Key) (req : Request) : Request :=
  match req with
  | .fields arm values forward => .fields arm (values.map (Option.map key)) forward
  | .element k => .element (key k)
  | .retained v parts => .retained v (parts.map (Request.rename key))

private def NodeData.rename (key : Key -> Key) (n : Node) : Node :=
  {n with
    ty := n.ty.map fun t => {t with args := t.args.map key}
    needs := n.needs.map (Request.rename key)}

/-- Before the match supplies a destination, an omitted operand is an
    ordinary sibling: it can both use and supply evidence, including a
    literal default shared with another open worker. If only the destination
    revealed this field, check its worker against that type separately. -/
private def splice (out : Key) (src : Graph) (check : Option (Ty -> Bool)) : Producer := do
  if (<- get).receiving then
    if let some accepts := check then
      let k <- fresh
      modify fun g => {g with fieldChecks := (k,accepts) :: g.fieldChecks}
      return k
  let start <- modifyGet fun g : Graph => (g.nodes.size, g)
  let key := fun k => start + k
  for item in src.nodes do
    let n := item.rename key
    modify fun g => {g with nodes := g.nodes.push {n with parent := key n.parent}}
  modify fun g => {g with
    exposed := src.exposed.map key ++ g.exposed
    conversions := (src.conversions.map fun (i,j,b) => (key i,key j,b)) ++ g.conversions
    deferredFields := src.deferredFields || g.deferredFields}
  return key out

private def supply (ty : Application) (req : Request) : Build Unit := do
  if let .retained _ parts := req then
    let mut slots : Std.HashMap Key Key := {}
    for y in ty.args do
      if slots.contains y then continue
      let x ← fresh
      link x y true
      slots := slots.insert y x
    let args := ty.args.map fun y => slots[y]!
    for part in parts do supply {ty with args} part
    return
  if let .element out := req then
    if ty.head matches .array .. | .slice .. | .view .. | .buf .. | .compact .. | .named "mutslice" _ then
      if let [v] := ty.args then return ← link out v
    if ty.head matches .bytes | .mutbytes | .packedBytes .. then return ← link out (← known .octet)
    failure
  let .fields arm values forward := req | failure
  let fields := values.filterMap id
  if let (.array count _,[elem]) := (ty.head,ty.args) then
    guard (arm.isEmpty && count == fields.length)
    for item in fields do link elem item
    return
  if (ty.head.isScalar || (ty.head matches .var _)) && arm.isEmpty && fields.length == 1 then return
  let .named name _ := ty.head | failure
  let some (params,slots) := forward values name | failure
  guard (params.length == ty.args.length)
  let bs := Std.HashMap.ofList (params.zip ty.args)
  for (formal,arg) in slots do
    let k ← match arg with
      | .input i => pure i
      | .again k => do create (← node k)
      | .value t => scalar t
      | .supplied out src check => splice out src check
    link (← term bs formal) k

private def merge (i j : Key) (a b : Node) : Build Unit := do
  if let (some left, some right) := (a.ty,b.ty) then
    guard (left.head == right.head && left.args.length == right.args.length)
    for x in left.args, y in right.args do link x y
  let ty := a.ty <|> b.ty
  let requests := b.needs ++ a.needs
  if let some t := ty then for req in requests do supply t req
  write j {parent := i}
  write i {
    parent := i
    rank := max a.rank (b.rank + 1)
    ty := ty
    typed := b.typed ++ a.typed
    hints := b.hints ++ a.hints
    integer := a.integer || b.integer
    computed := a.computed || b.computed
    negative := a.negative || b.negative
    fractional := a.fractional || b.fractional
    floatBound := a.floatBound || b.floatBound
    integerBound := a.integerBound || b.integerBound
    needs := if ty.isSome then [] else requests}

private def unify (x y : Key) : Build Unit := do
  let i ← root x
  let j ← root y
  unless i == j do
    let a ← node i
    let b ← node j
    if a.rank < b.rank then merge j i b a else merge i j a b

private def fits (src dst : Ty) : Bool :=
  !(scalarFit src dst false matches .checked)

private inductive Need where
  | evidence | numericType | incompatible (x y : Ty)

private def evidence (x : Option α) : Except Need α := x.elim (.error .evidence) .ok

private def NodeData.numericRequest (n : Node) := n.needs.any (fun | .fields "" vs _ => (vs.filterMap id).length == 1 | .retained v _ => v | _ => false)

/-- Select a supplied type that can receive all fresh scalar operands. -/
private def choose (n : Node) : Except Need (Option Application) := do
  let candidates := n.typed
  let v :: vs := candidates | return n.ty
  if v == .boolean && (n.computed && (n.integer || n.integerBound) || n.numericRequest) &&
      vs.all (· == .boolean) then return n.ty
  let prefer := fun a b => if fits a b then b else a
  let app := n.ty.getD {head := vs.foldl prefer v}
  unless app.args.isEmpty do throw Need.evidence
  for t in candidates do
    unless fits t app.head do throw (.incompatible t app.head)
  return some app

private def Request.inputs (req : Request) : List Key :=
  match req with
  | .fields _ values _ => values.filterMap id
  | .element k => [k]
  | .retained _ parts => parts.flatMap Request.inputs

/-- Follow result slots, and also the supplied fields of any open
    constructor when preparing to reuse a worker's result. -/
private def dependencies (nodes : Array Node) (roots : List Key) (requests := false) : Option (List Key) := do
  let canon := leader nodes
  let children := fun j =>
    let n := nodes[j]!
    let fields := if requests then n.needs.flatMap Request.inputs else []
    Except.ok (((n.ty.elim [] Application.args) ++ fields).map canon)
  let (order,cycle) ← (Vive.Analysis.Postorder.ofRoots roots children).toOption
  guard (!cycle)
  return order

private def fixFields (key : Key) : Build Unit := do
  let order ← liftM <| dependencies (← get).nodes [← root key]
  for k in order do
    let n ← node k
    let .ok ty := choose n | failure
    let needs := match n.needs with
      | [] | [.retained ..] => n.needs
      | reqs => [.retained n.numericRequest reqs]
    write k {n with ty, needs, typed := []}

private def drain (g : Graph) : Option (Unit × Graph) := do
  let (x,y,locked) :: rest := g.pending | return ((),g)
  let step := do
    if locked then fixFields x
    unify x y
  let (_,g) ← step.run {g with pending := rest}
  drain g
partial_fixpoint

@[inline] private def resolve (inputs : Build α) := (inputs <* drain).run {}

/-- Observe unresolved parameters immediately after applying the worker's
    inputs, before a constructor can merge them with sibling fields. -/
def exposeWorker (value : Producer) : Producer := do
  let k ← value
  let nodes := (← get).nodes
  let order ← liftM <| dependencies nodes [k]
  for i in order do
    let .ok ty := choose nodes[i]! | failure
    if ty.isNone then modify fun g => {g with exposed := i :: g.exposed}
  return k

def observeConversion (out payload : Key) (takesFloat : Bool) : Build Unit := do
  unless (← get).exposed.isEmpty do
    modify fun g => {g with conversions := (out,payload,takesFloat) :: g.conversions}

/-- A scalar operation can finish selecting its workers locally and
    convert the result later. A constructor cannot: its fields receive
    the final element types directly. Preserve each inner boundary. -/
def scalarBoundary (value : Producer) : Producer := do
  -- A pending sibling can splice a supplied worker while draining.
  -- Solve only this expression's links before hiding its local workers.
  let (outer,prior) ← modifyGet fun g : Graph => ((g.exposed,g.pending), {g with pending := []})
  let k ← value
  drain
  unless prior.isEmpty do modify fun g => {g with pending := prior}
  let i ← root k
  let n ← node i
  let compact := n.ty.isNone && (n.typed matches _ :: _ :: _)
  -- Replayed workers prepend fresh keys. A closed scalar prefix
  -- contributes just its selected type to the next operator, even
  -- when the next operand introduces another open worker.
  if !compact && (← get).exposed.head? == outer.head? then return i
  match choose n with
  | .ok (some ty) =>
    if ty.head.isScalar then
      if compact then write i {n with typed := [ty.head]}
      modify fun g => {g with exposed := outer}
  | .ok none =>
    -- With typed operands this can only be a run of predicates beside
    -- an open number. Keep one constraint, not a Boolean destination.
    if compact then write i {n with typed := [.boolean]}
  | .error _ => pure ()
  return i

private def NodeData.predicate (n : Node) :=
  -- A non-Boolean typed operand cannot initialize a Boolean. Avoid
  -- resolving a growing numeric prefix just to rule out this case.
  n.typed.head?.all (· == .boolean) && (choose n).toOption.join.any (·.head == .boolean)

@[inline] private def NodeData.untyped (n : Node) := n.ty.isNone && n.typed.isEmpty

private def NodeData.openNumber (n : Node) := n.untyped && (n.integer || n.integerBound || n.numericRequest)

def calculation (negative : Bool) : Build Key := create {integer := true,computed := true,negative}

/-- An integer calculation can receive another numeric width. A Boolean
    argument alone leaves that calculation at its default width. -/
def numericResult (key : Key) : Build Key := do
  let i ← root key
  let v ← node i
  -- A bounded choice against a predicate is not itself a numeral.
  -- The enclosing arithmetic supplies a default, just as it would
  -- for a lone open integer worker, without selecting Boolean storage.
  let openChoice := v.computed && !v.integer && v.integerBound && (choose v matches .ok none)
  if (v.untyped && !v.computed) || openChoice then write i {v with integer := true, computed := true}
  return i

/-- A numeric operator using a predicate still needs an integer width. -/
def numericOperand (i : Key) : Build Key := do
  if (← node i).predicate then calculation false else numericResult i

def arithmetic (x y : Key) : Build Key := do
  if (← node x).predicate then return ← numericOperand y
  unless (← node y).predicate do link x y
  numericResult x

/-- An integer alternative can receive a predicate without narrowing
    the literal domain. Other peers still determine missing arguments. -/
def alternative (declared : Bool) (x y : Key) : Build Key := do
  if (← node x).untyped || (← node y).untyped then
    drain
    let a ← node (← root x)
    let b ← node (← root y)
    if (b.openNumber && a.predicate) || (a.openNumber && b.predicate) then
      let n := if a.openNumber then a else b
      -- An integer bound excludes Boolean without supplying a default width.
      if n.integerBound then
        if declared then write n.parent {n with computed := true}
      else discard <| numericResult n.parent
      -- A declared choice checks every predicate against the eventual width.
      unless declared do return n.parent
  unify x y
  root x

def numericDestination (key : Key) (dst : Ty) (choice : Bool) : Build Unit := do
  drain
  let i ← root key
  let n ← node i
  if choice then
    -- The completed group either supplies a common type or must fit the receiver.
    match choose n with
    | .ok (some t) => return ← write i {n with ty := some t, typed := []}
    | .error _ => return ← link i (← known dst)
    | .ok none => pure ()
  -- Choose the arithmetic domain before converting its result.
  if choice || n.untyped then
    if (dst matches .fp _) && n.computed && n.integer && !(n.fractional || n.floatBound || n.numericRequest) then return
    if n.negative && dst.intDomain?.any (·.lo ≥ 0) then return
  destination key dst

private def close (n : Node) : Except Need Application := do
  if let some t ← choose n then return t
  if let t :: ts := n.hints then
    unless ts.all (· == t) do throw Need.evidence
    return {head := t}
  if n.fractional then return {head := .fp .binary64}
  if n.numericRequest then throw Need.numericType
  unless n.integer do throw Need.evidence
  return {head := if n.negative then .ofIntDomain (.full ⟨true,.u64⟩) else .word}

/-- Supply the window's element type while keeping the producer's
    array or buffer and any shared reference to it. -/
def windowParent? (producer : Build Key) (elem : Ty) : Option Ty := do
  let (k,g) ← resolve producer
  let typeAt := fun i => g.nodes[leader g.nodes i]!.ty
  let container : Ty → Option Ty
    | .array n _ => some (.array n elem)
    | .buf _ => some (.buf elem)
    | _ => none
  let source ← typeAt k
  if source.head matches .ref _ then
    return .ref (← container (← typeAt source.args.head!).head)
  container source.head

private def assembleWith (nodes : Array Node) (wanted : List Key)
    (select : Key → Node → Except Need Application) : Except Need (List Ty) := do
  let canon := leader nodes
  let roots := wanted.map canon
  let order ← evidence <| dependencies nodes roots
  let mut types := Array.replicate nodes.size Ty.word
  for i in order do
    let t ← select i nodes[i]!
    let args := t.args.map fun arg => types[canon arg]!
    let result := match t.head with
      | .named name _ => Ty.named name args
      | other => args.head?.elim other other.withInner
    types := types.set! i result
  return roots.map fun i => types[i]!

private def assemble (nodes : Array Node) (wanted : List Key) : Except Need (List Ty) :=
  assembleWith nodes wanted fun _ => close

/-- Classify just the worker's returned parameter before selecting a default.
    Other fields can have independent types or still need a receiver. -/
def literalEvidence (worker : Producer) (fallback : Evidence) (numeric := false) : Evidence := Id.run do
  let some (i,net) := worker.run {} | return fallback
  let mut v := net.nodes[i]!
  unless net.pending.isEmpty do
    let some (_,g) := drain net | return fallback
    v := g.nodes[leader g.nodes i]!
  unless v.untyped do return if numeric && v.predicate then .digits else .typed
  if v.fractional || v.floatBound then return .floating
  if v.numericRequest then return .contextual
  if v.integer then return if v.negative then .signed else .digits
  return if v.needs.isEmpty then .digits else fallback

private def selectArgs (inputs : Build (List Key)) : Except Need (List Ty) := do
  let (wanted,net) ← evidence <| resolve inputs
  assemble net.nodes wanted

/-- Unknown syntax needs the ordinary checker. A digit-only default
    cannot supply the target of an anonymous numeric conversion. -/
def infer (inputs : Build (List Key)) (choice? : Option (Ty → String) := none) :
    Except String (Option (List Ty)) :=
  match selectArgs inputs with
  | .ok types => .ok (some types)
  | .error .evidence => .ok none
  | .error (.incompatible a b) =>
    if let some name := choice? then
      .error s!"No common width for {name a} and {name b}. Specify a result type or a worker type argument."
    else .ok none
  | .error .numericType => .error ".(...) needs an expected type or a typed peer. Name the numeric type to convert."

/-- Freeze each independently known input before linking the partially
    determined result to a consumer. Keep a request for missing fields. -/
def retain (value : Producer) : Producer := do
  let k ← value
  drain
  let i ← root k
  if let .ok (some ty) := choose (← node i) then
    if ty.head.isScalar then return ← scalar ty.head
  fixFields i
  return i

private def replay (ns : Array Node) (i : Key) : Option Producer := do
  let n := ns[i]!
  if n.needs.isEmpty && n.ty.all (·.args.isEmpty) then return create n
  let order ← dependencies ns [i] true
  let mut ids : Std.HashMap Key Key := {}
  for j in order do ids := ids.insert j ids.size
  return do
    let start ← modifyGet fun g : Graph => (g.nodes.size, g)
    let key := fun k => start + ids[leader ns k]!
    for j in order do discard (create ((ns[j]!).rename key))
    return key i

/-- A worker supplies a compact result plan, including any constructors
    that still need their nominal type. Copies share no inference variables. -/
def summarize (value : Producer) : Option Producer := do
  let (i,net) ← (retain value).run {}
  replay net.nodes i

/-- A numeric `.(x)` can supply a width to `x`, unlike the ordinary
    constructor equations, which only infer the enclosing type. Replay
    outside in so nested conversions receive the same context as lowering.
    Nominal and array fields are supplied by their layout instead. -/
private def workerTypes (shapes : RecordShapes) (g : Graph) : Option (List Ty) := do
  let pass : Build Unit := do
    -- A whole array of conversions can share one set of typed peers.
    let mut shared : Std.HashMap Key (Option Ty) := {}
    for (out,payload,takesFloat) in g.conversions do
      let i ← root out
      let n ← node i
      let cached := shared[i]?
      let target := match cached with
        | some t => t
        | none => (close n).toOption.map (·.head)
      if cached.isNone && (n.typed matches _ :: _ :: _) then shared := shared.insert i target
      let some ty := target | continue
      let src ← root payload
      if shapes.integerCarrier ty then
        -- An integer cast consumes an already evaluated floating value.
        -- Its precision comes from the payload, never the integer target.
        let arg ← node src
        if arg.fractional || arg.floatBound then continue
      else unless takesFloat && (shapes.floatSpelling? ty).isSome do continue
      -- The payload may be a previously unresolved conversion itself.
      if !shared.isEmpty then shared := shared.erase src
      numericDestination payload ty true
      drain
  let (_,result) ← pass.run g
  (assemble result.nodes result.exposed).toOption

private def guardFor? (shapes : RecordShapes) (out : Key) (g : Graph) : Option (Ty -> Bool) := Id.run do
  if g.exposed.isEmpty && !g.deferredFields then return none
  let some before := workerTypes shapes g | return some (fun _ => false)
  return some fun dst => Id.run do
    -- The projection exposes the referent even when all arms lend it.
    let receive : Build Unit := do link out (<- known dst.referent)
    let some (_,received) := (receive <* drain).run {g with receiving := true} | return false
    if !received.fieldChecks.isEmpty then
      let .ok types := assemble received.nodes (received.fieldChecks.map Prod.fst) | return false
      for (_,check) in received.fieldChecks, ty in types do
        unless check ty do return false
    let some after := workerTypes shapes received | return false
    return before == after

def workerGuard? (shapes : RecordShapes) (value : Producer) : Option (Ty -> Bool) := Id.run do
  let some (out,g) := resolve value | return some (fun _ => false)
  return guardFor? shapes out g

def suppliedField? (shapes : RecordShapes) (value : Producer) : Option FieldValue := do
  let (out,g) <- resolve value
  return .supplied out g (guardFor? shapes out g)

/-- Preserve supplied leaves without choosing defaults for open ones.
    Passing Pair<V,Cell<V>> to Pair<T,U> makes U = Cell<T>. A variable
    without a top-level formal gets a row-local name, never the spelling
    of an outer parameter. Equal defaults do not introduce equations. -/
private def inputAliases (args : Bindings) (nodes : Array Node) : Option TypeBindings.Env := do
  if args.size < 2 then return []
  let entries := args.toList
  let names := Std.HashMap.ofList <| entries.map fun (name,k) => (leader nodes k,name)
  let types ← (assembleWith nodes (entries.map Prod.snd) fun k n => do
    if let some t ← choose n then
      unless t.head matches .var _ do return t
    let name := names[k]?.getD s!"#input{k}"
    return {head := .var name}).toOption
  return (entries.zip types).filterMap fun ((name,_),t) =>
    if t == .var name then none else some (name,t)

structure Projections where
  nodes : Array (Option Producer)
  aliases : TypeBindings.Env := []

/-- Resolve one input graph. Replay only the constraints reachable
    from the requested output, without defaulting any other output. -/
def projections (inputs : Build Bindings) (types : Array (Option Ty)) : Option Projections := do
  let ((args,keys),g) ← resolve do
    let args ← inputs
    return (args,← types.mapM fun t => t.mapM (term args))
  let nodes := keys.map fun key => key.bind fun k => replay g.nodes (leader g.nodes k)
  return ⟨nodes,← inputAliases args g.nodes⟩

/-- Positions sharing an open parameter in one arm remain linked
    through all other arms. Parameter names are local to each arm. -/
def columnGroups (arity : Nat) (rows : List (Array (Option String))) : Except String (List (List Nat)) := do
  let connect : Build (List (List Nat)) := do
    for _ in [:arity] do discard fresh
    for row in rows do
      let mut first : Bindings := {}
      for arg in row, i in [:arity] do
        if let some name := arg then
          if let some j := first[name]? then unify i j
          else first := first.insert name i
    let mut groups : Std.HashMap Key (List Nat) := {}
    for i in [:arity] do
      let j ← root i
      groups := groups.insert j (i :: groups.getD j [])
    return groups.toList.filterMap fun (_,is) => if is.length > 1 then some is.reverse else none
  (connect.run' {}).elim (.error "Cannot determine common result fields.") .ok

end Vive.Surface.Frame.TypeNet

namespace Vive.Surface.Frame

inductive ProducerQuery where
  | ordinary
  | written (expected : Option String) (read : Bool)
  | worker (read : Bool)
  | contextual
  deriving DecidableEq, Hashable

abbrev ProducerQuery.Answer : ProducerQuery → Type
  | .ordinary => String × Option (List (Expr × String))
  | .written .. => OperandType
  | .worker .. => Option TypeNet.Producer
  | .contextual => Bool

end Vive.Surface.Frame

namespace Vive.Surface.Frame.TypeNet

/-- Conflicting peers must fit every receiver of their shared argument.
    Register all such demands before resolving any one of them. -/
def resultReceivers (receivers : List (Key × Core.Ty)) : Build Unit := do
  drain
  for (k,t) in receivers do
    if (choose (← node (← root k))) matches .error _ then link k (← known t)
  for (k,t) in receivers do numericDestination k t true

end Vive.Surface.Frame.TypeNet
