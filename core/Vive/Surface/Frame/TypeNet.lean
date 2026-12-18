-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Numeric
import Vive.Surface.Frame.Callable
import Vive.Analysis.Postorder
import Vive.Analysis.ResultOrder

namespace Vive.Surface.Frame.TypeNet
open Vive.Core
open scoped Vive.Analysis.ResultOrder

abbrev Key := Nat

inductive FieldValue where
  | input (key : Key)
  | value (ty : Ty)
  | again (key : Key)

abbrev FieldMap := String → Option (List String × List (Ty × FieldValue))

inductive Request where
  | fields (arm : String) (values : List Key) (forward : FieldMap)
  | element (out : Key)

structure Application where
  head : Ty
  args : List Key := []

private def Application.structured (v : Application) :=
  !v.args.isEmpty || (v.head matches .named ..)

inductive Use where
  | fresh | stored | hint
  deriving BEq, Hashable

structure Edge where
  src : Key
  dst : Key
  use : Use := .fresh
  deriving BEq, Hashable

structure Node where
  parent : Key := 0
  rank : Nat := 0
  ty : Option Application := none
  needs : List Request := []
  typed : List Ty := []
  origin : Option Key := none
  receipt : Option Key := none
  integer : Bool := false
  computed : Bool := false
  negative : Bool := false
  fractional : Bool := false
  floatBound : Bool := false
  deriving Inhabited

structure Graph where
  nodes : Array Node := #[]
  pending : List (Key × Key) := []
  conversions : List Edge := []
  shapesOnly : Bool := false
  copies : Std.HashMap (Key × Key) Key := {}

abbrev Build := StateT Graph (Except String)
abbrev Producer := Build Key

private def node (key : Key) : Build Node := return (← get).nodes[key]!
private def write (key : Key) (v : Node) : Build Unit :=
  modify fun g => {g with nodes := g.nodes.set! key v}

private def create (n : Node) : Build Key := do
  let i := (← get).nodes.size
  modify fun g => {g with nodes := g.nodes.push {n with parent := i}}
  return i

def fresh : Build Key := create {}
def parameter (floatBound : Bool) : Build Key := create {floatBound}
def floating : Build Key := create {fractional := true}
def number (negative := false) : Build Key := create {integer := true,negative}
private def application (head : Ty) (args : List Key) : Build Key := do
  let t := Application.mk head args
  if (← get).shapesOnly && !t.structured then fresh else create {ty := some t}

abbrev Bindings := Std.HashMap String Key

/-- Only the parameters of this application are flexible. A variable
    from the enclosing declaration stays rigid. -/
def term (bindings : Bindings) (ty : Ty) : Build Key := do
  match ty with
  | .var name => if let some key := bindings[name]? then return key else application ty []
  | .named name args => application (.named name []) (← args.mapM (term bindings))
  | other => match _h : other.inner? with
    | some child => application (other.withInner .word) [← term bindings child]
    | none => application other []
termination_by sizeOf ty
decreasing_by
  · decreasing_tactic
  · exact Ty.inner_lt _h

def known (ty : Ty) := term {} ty

/-- A typed value may widen when it initializes a fresh scalar slot. -/
def scalar (ty : Ty) : Build Key :=
  if ty.isScalar then create {typed := [ty]} else known ty

/-- A worker determines its result from its inputs before any conversion. -/
def result (use : Use) (worker : Key) : Build Key := do
  let dst ← fresh
  modify fun g => {g with conversions := ⟨worker,dst,use⟩ :: g.conversions}
  return dst

def link (x y : Key) : Build Unit := modify fun g => {g with pending := (x,y) :: g.pending}

def windowElement? : Ty → Option Ty
  | .view false t | .slice t => some t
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

/-- A shared window borrows the producer's storage at its element type.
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
  let dst ← known hint
  modify fun g => {g with conversions := ⟨key,dst,.hint⟩ :: g.conversions}


private def root (i : Key) (g : Graph) : Except String (Key × Graph) := do
  let n := g.nodes[i]!
  if n.parent == i then return (i,g)
  let (r,g) ← root n.parent g
  if n.parent == r then return (r,g)
  return (r,{g with nodes := g.nodes.set! i {n with parent := r}})
partial_fixpoint

def construct (arm : String) (fields : List Key) (forward : FieldMap) : Build Key :=
  create {needs := [.fields arm fields forward]}

private def supply (ty : Application) (req : Request) : Build Unit := do
  if let .element out := req then
    if ty.head matches .array .. | .slice .. | .view .. | .buf .. then
      if let [v] := ty.args then return ← link out v
    if ty.head matches .bytes | .mutbytes | .packedBytes .. then return ← link out (← known .octet)
    throw "expected an array or window"
  let .fields arm fields forward := req | throw "expected fields"
  if let (.array count _,[elem]) := (ty.head,ty.args) then
    unless arm.isEmpty && count == fields.length do throw "wrong array length"
    for item in fields do link elem item
    return
  if ty.head.isScalar && arm.isEmpty && fields.length == 1 then return
  let .named name _ := ty.head | throw "expected a constructor"
  let some (params,slots) := forward name | throw s!"unknown constructor {name} {arm}"
  unless params.length == ty.args.length do throw "wrong type argument count"
  let bs := Std.HashMap.ofList (params.zip ty.args)
  for (formal,arg) in slots do
    let k ← match arg with
      | .input i => pure i
      | .again k => do create (← node k)
      | .value t => scalar t
    link (← term bs formal) k

private def merge (i j : Key) (a b : Node) : Build Unit := do
  if let (some left, some right) := (a.ty,b.ty) then
    unless left.head == right.head && left.args.length == right.args.length do
      throw s!"conflicting types {left.head.spelling} and {right.head.spelling}"
    for x in left.args, y in right.args do link x y
  if let (some x,some y) := (a.receipt,b.receipt) then link x y
  let ty := a.ty <|> b.ty
  let requests := b.needs ++ a.needs
  if let some t := ty then for req in requests do supply t req
  write j {parent := i}
  write i {
    parent := i
    rank := max a.rank (b.rank + 1)
    ty := ty
    typed := b.typed ++ a.typed
    origin := a.origin <|> b.origin
    receipt := a.receipt <|> b.receipt
    integer := a.integer || b.integer
    computed := a.computed || b.computed
    negative := a.negative || b.negative
    fractional := a.fractional || b.fractional
    floatBound := a.floatBound || b.floatBound
    needs := if ty.isSome then [] else requests}

private def unify (x y : Key) : Build Unit := do
  let i ← root x
  let j ← root y
  unless i == j do
    let a ← node i
    let b ← node j
    if a.rank < b.rank then merge j i b a else merge i j a b

private def drain (g : Graph) : Except String (Unit × Graph) := do
  let (x,y) :: rest := g.pending | return ((),g)
  let (_,g) ← (unify x y).run {g with pending := rest}
  drain g
partial_fixpoint

private def fits (src dst : Ty) : Bool :=
  !(scalarFit src dst false matches .checked)

private inductive Need where
  | evidence | numericType

private def evidence (x : Except String α) : Except Need α := Except.mapError (fun _ => .evidence) x

/-- Select a supplied type that can receive all fresh scalar operands. -/
private def choose (n : Node) (values : List Ty) : Except Need (Option Application) := do
  let candidates := values ++ n.typed
  let v :: vs := candidates | return n.ty
  if n.computed && n.integer && candidates.all (· == .boolean) then return n.ty
  let prefer := fun a b => if fits a b then b else a
  let app := n.ty.getD {head := vs.foldl prefer v}
  unless app.args.isEmpty && candidates.all (fits · app.head) do
    throw Need.evidence
  return some app

private def Node.numericRequest (n : Node) := n.needs.any (fun | .fields "" [_] _ => true | _ => false)

private def Node.predicate (n : Node) :=
  (choose n []).toOption.join.any (·.head == .boolean)

@[inline] private def Node.untyped (n : Node) := n.ty.isNone && n.typed.isEmpty

private def Node.openNumber (n : Node) := n.untyped && (n.integer || n.numericRequest)

def calculation (negative : Bool) : Build Key := create {integer := true,computed := true,negative}

/-- An integer calculation can receive another numeric width. A Boolean
    argument alone leaves that calculation at its default width. -/
private def numericResult (key : Key) : Build Key := do
  let i ← root key
  let v ← node i
  if v.untyped && !v.computed then write i {v with computed := true}
  return i

/-- A numeric operator using a predicate still needs an integer width. -/
def numericOperand (i : Key) : Build Key := do
  if (← node i).predicate then calculation false else numericResult i

inductive GroupRole where
  | choice | numeric | xor
  deriving BEq

/-- An integer alternative can receive a predicate without narrowing
    the literal domain. Other peers still determine missing arguments. -/
def alternative (x y : Key) (role := GroupRole.choice) : Build Key := do
  if role != .choice then
    -- Two predicates keep a Boolean XOR. Other arithmetic still needs a width.
    if (← node x).predicate then
      return ← if role == .xor then numericResult y else numericOperand y
    if (← node y).predicate then return ← numericResult x
  else if (← node x).untyped || (← node y).untyped then
    drain
    let a ← node (← root x)
    let b ← node (← root y)
    if b.openNumber && a.predicate then return ← numericResult y
    if a.openNumber && b.predicate then return ← numericResult x
  link x y
  if role == .choice then pure x else numericResult x

def needsSignedWidth (key : Key) : Build Bool := do
  drain
  let n ← node (← root key)
  return n.untyped && n.negative

private def close (n : Node) : Except Need Application := do
  if let some t ← choose n [] then return t
  if n.fractional then return {head := .fp .binary64}
  if n.numericRequest then throw Need.numericType
  unless n.integer do throw Need.evidence
  return {head := if n.negative then .ofIntDomain (.full ⟨true,.u64⟩) else .word}

private def flatten : Build Unit := do
  for i in [: (← get).nodes.size] do discard <| root i

/-- Only explicit applications have children. Defaults and scalar fits
    contribute no edges to the occurs check or to reassembly. -/
private def dependencies (nodes : Array Node) (wanted : List Key) : Except String (List Key) := do
  let canon := fun i => nodes[i]!.parent
  let (order,cycle) ← Vive.Analysis.Postorder.ofRoots (wanted.map canon) fun i =>
    .ok (nodes[i]!.ty.elim [] fun t => t.args.map canon)
  if cycle then throw "recursive type"
  return order

/-- Keep the independently determined part of a worker result. A scalar
    can initialize a wider slot. In a compound result each determined
    child is fixed, and uses of an unbound parameter share one node. -/
def summarize (value : Build Key) : Option (Build Key) := do
  let (key,net) ← (value.run {}).toOption
  guard net.conversions.isEmpty
  let (_,net) ← (drain net).toOption
  let (i,net) ← (root key net).toOption
  let n := net.nodes[i]!
  guard n.needs.isEmpty
  let known ← (choose n []).toOption
  if let some t := known then
    if t.head.isScalar then return scalar t.head
  else
    if n.fractional then return floating
    guard n.integer
    return create {integer := true, computed := n.computed, negative := n.negative, floatBound := n.floatBound}
  let (_,net) ← (flatten net).toOption
  let order ← (dependencies net.nodes [i]).toOption
  let mut rows : Array Node := #[]
  let mut ids : Std.HashMap Key Key := {}
  for j in order do
    let v := net.nodes[j]!
    guard v.needs.isEmpty
    let ty ← (choose v []).toOption
    let ty := ty.map fun t => {t with args := t.args.map fun id => ids[net.nodes[id]!.parent]!}
    ids := ids.insert j rows.size
    rows := rows.push {ty, computed := v.computed, integer := v.integer, negative := v.negative, fractional := v.fractional, floatBound := v.floatBound}
  let last := ids[i]!
  let plan : Build Key := do
    let first := (← get).nodes.size
    for v in rows do
      let ty := v.ty.map fun t => {t with args := t.args.map (first + ·)}
      discard (create {v with ty})
    return first + last
  return plan

/-- Discover structure before propagating numeric evidence across results. -/
private def shapes (g : Graph) : Except String (Array Node) := do
  let erase := fun (n : Node) => {n with ty := n.ty.filter Application.structured, typed := []}
  let pass : Build Unit := do
    for e in g.conversions do link e.src e.dst
    drain
    flatten
  let (_,s) ← pass.run {nodes := g.nodes.map erase, shapesOnly := true}
  discard <| dependencies s.nodes (g.conversions.map Edge.src)
  return s.nodes

/-- Receive an array or buffer at the window's element type. -/
def windowParent? (producer : Build Key) (elem : Ty) : Option Ty := do
  let (k,g) ← (producer.run {}).toOption
  let (_,g) ← (drain g).toOption
  let (i,g) ← (root k g).toOption
  let container ← if let some t := g.nodes[i]!.ty then pure t.head else do
    let ns ← (shapes g).toOption
    pure (← ns[ns[i]!.parent]!.ty).head
  match container with
  | .array n _ => some (.array n elem)
  | .buf _ => some (.buf elem)
  | _ => none

private def reveal (k : Key) (shape : Application) : Build Application := do
  let i ← root k
  let n ← node i
  if let some t := n.ty then
    unless t.head == shape.head && t.args.length == shape.args.length do
      throw "worker result has a different type"
    return t
  let origin := n.origin.getD i
  let args ← shape.args.mapM fun slot => do
    let id := (origin,slot)
    if let some key := (← get).copies[id]? then return key
    let key ← create {origin := some origin}
    modify fun g => {g with copies := g.copies.insert id key}
    return key
  let t := {shape with args}
  write i {n with ty := some t,needs := []}
  for req in n.needs do supply t req
  drain
  return t

private def expose (shape : Array Node) (queue : List (Key × Edge))
    (seen : Std.HashSet Edge) (g : Graph) : Except String Graph := do
  let (k,e) :: rest := queue | return g
  if seen.contains e then return ← expose shape rest seen g
  let seen := seen.insert e
  let some t := shape[shape[k]!.parent]!.ty |
    expose shape rest seen {g with conversions := e :: g.conversions}
  let (a,g) ← (reveal e.src t).run g
  let (b,g) ← (reveal e.dst t).run g
  let mut queued := rest
  for child in t.args, x in a.args, y in b.args do
    queued := (child,⟨x,y,if e.use == .hint then .hint else .stored⟩) :: queued
  expose shape queued seen g
partial_fixpoint

/-- A scalar result admits a widening conversion. The type arguments
    of a completed aggregate must agree exactly with its receiver. -/
private def convert (g : Graph) : Except String Graph := do
  let structural := fun i => g.nodes[g.nodes[i]!.parent]!.ty.any Application.structured
  unless g.conversions.any (fun e => structural e.src || structural e.dst) do return g
  let shape ← shapes g
  let queue := g.conversions.map fun e => (e.src,e)
  let g ← expose shape queue {} {g with conversions := []}
  let finish : Build Unit := do
    for e in (← get).conversions do
      unless e.use == .stored do continue
      let i ← root e.src
      let n ← node i
      if let some j := n.receipt then link j e.dst
      else write i {n with receipt := some e.dst}
    drain
    flatten
  return (← finish.run g).2

private structure Flow where
  inputs : List Edge := []
  outputs : List Edge := []
  deriving Inhabited

/-- Determine a worker from its own inputs first. Fill unresolved
    parameters from destinations in reverse dependency order. -/
private def resolve (nodes : Array Node) (edges : List Edge) (defaults : Bool) : Except Need (Array Node) := do
  if edges.isEmpty then return nodes
  let mut flow := Array.replicate nodes.size ({} : Flow)
  let mut exposed := []
  for e in edges do
    let a := nodes[e.src]!.parent
    let b := nodes[e.dst]!.parent
    let e := {e with src := a, dst := b}
    if a == b then continue
    flow := flow.modify a fun f => {f with outputs := e :: f.outputs}
    flow := flow.modify b fun f => {f with inputs := e :: f.inputs}
    exposed := b :: exposed
  let (order,cycle) ← evidence <| Vive.Analysis.Postorder.ofRoots exposed fun i => .ok (flow[i]!.inputs.map Edge.src)
  if cycle then throw Need.evidence
  let mut ns := nodes
  for i in order do
    let mut n := ns[i]!
    let mut inputs := []
    for e in flow[i]!.inputs do
      if e.use == .hint then continue
      let pred := ns[e.src]!
      if let some ty := pred.ty then
        if e.use == .stored then
          if n.ty.any (·.head != ty.head) then throw Need.evidence
          n := {n with ty := some ty}
        else inputs := ty.head :: inputs
      else
        n := {n with
          needs := if n.needs.isEmpty then pred.needs else n.needs
          integer := n.integer || pred.integer
          computed := n.computed || pred.computed
          negative := n.negative || pred.negative
          fractional := n.fractional || pred.fractional
          floatBound := n.floatBound || pred.floatBound}
    let ty ← choose n inputs
    if ty.any (fun t => !t.args.isEmpty) then throw Need.evidence
    ns := ns.set! i {n with ty, typed := []}
  unless defaults do return ns
  for i in order.reverse do
    let n := ns[i]!
    let targets := flow[i]!.outputs.filterMap fun e =>
      if e.use == .hint && n.ty.isSome then none else ns[e.dst]!.ty.map (·,e.use == .stored)
    let ty ← close {n with ty := n.ty <|> (targets.head?.map Prod.fst)}
    unless targets.all (fun (dst,rigid) => if n.ty.isNone || rigid then ty.head == dst.head else fits ty.head dst.head) do
      throw Need.evidence
    ns := ns.set! i {n with ty := some ty}
  return ns

private def assemble (nodes : Array Node) (wanted : List Key) : Except Need (List Ty) := do
  let canon := fun i => nodes[i]!.parent
  let order ← evidence <| dependencies nodes wanted
  let mut types := Array.replicate nodes.size Ty.word
  for i in order do
    let t ← close nodes[i]!
    let args := t.args.map fun arg => types[canon arg]!
    let result := match t.head with
      | .named name _ => Ty.named name args
      | other => args.head?.elim other other.withInner
    types := types.set! i result
  return wanted.map fun i => types[canon i]!

private def prepare (net : Graph) (defaults : Bool) : Except Need (Array Node) := do
  let (_,net) ← evidence <| drain net
  let (_,net) ← evidence <| flatten net
  let net ← evidence <| convert net
  resolve net.nodes net.conversions defaults

/-- Classify just the worker's returned parameter before selecting a default.
    Other fields can have independent types or still need a receiver. -/
def literalEvidence (worker : Producer) (fallback : Evidence) : Evidence := Id.run do
  let .ok (i,net) := worker.run {} | return fallback
  let mut v := net.nodes[i]!
  unless net.conversions.isEmpty do
    let .ok ns := prepare net false | return fallback
    v := ns[ns[i]!.parent]!
  if v.ty.isSome || !v.typed.isEmpty then return .typed
  if v.fractional || v.floatBound then return .floating
  if v.numericRequest then return .contextual
  if v.integer then return if v.negative then .signed else .digits
  return fallback

private def selectArgs (inputs : Build (List Key)) : Except Need (List Ty) := do
  let (wanted,net) ← evidence <| inputs.run {}
  assemble (← prepare net true) wanted

/-- Unknown syntax needs the ordinary checker. A digit-only default
    cannot supply the target of an anonymous numeric conversion. -/
def infer (inputs : Build (List Key)) : Except String (Option (List Ty)) :=
  match selectArgs inputs with
  | .ok types => .ok (some types)
  | .error .evidence => .ok none
  | .error .numericType => .error ".(...) needs an expected type or a typed peer. Name the numeric type to convert."

def needsNumber (value : Producer) : Bool :=
  selectArgs (do return [← value]) matches .error .numericType

end Vive.Surface.Frame.TypeNet
