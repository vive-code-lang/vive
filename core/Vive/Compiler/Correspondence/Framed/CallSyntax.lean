-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Places
import Vive.Compiler.Correspondence.Framed.Names
import Vive.Compiler.Correspondence.Framed.ChildForward
import Vive.Compiler.Correspondence.Script
import Vive.Surface.Frame.ResidentRows
import Vive.Surface.Frame.OperandHints

/-! Logical calls supply the live formals in order. The two literal
    lists either agree directly or are joined by place forwarding. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token)

private theorem Explicit.map (h : Explicit (spelling ∘ f) xs) : Explicit spelling (xs.map f) := by
  intro x member
  obtain ⟨y,h',rfl⟩ := List.mem_map.mp member
  exact h y h'

theorem Forward.map (h : Forward (spelling ∘ f) xs fs args) :
    Forward spelling (xs.map f) (fs.map f) (args.map f) := by
  cases h with
  | explicit plain => exact .explicit plain.map
  | range marker lhs rhs left right =>
    simp only [List.map_cons,List.map_append]
    exact .range marker lhs.map rhs.map (by simpa using left) (by simpa using right)

def argumentName (e : Expr) : String :=
  if (Surface.Frame.operandRange? e).isSome then ".." else ""

abbrev InputAccess := Option (Frame.Lifetime.Access × List String)

structure InputRead where
  place : String
  first : String
  access : InputAccess := none
  middle? : Option (String × String) := none
  /-- Captured value and the point where it lends a position's view. -/
  lent? : Option (String × String) := none

def Windows.entire (first count : Expr) : Bool :=
  first matches .literal _ 0 && count matches .name {text := "..", ..}

structure Windows.Coordinate where
  expr : Surface.Expr
  scope : PlaceScope
  value : String
  saved : String
  first : String
  ready : String
  copied : String

def Windows.byteCount (stride : Nat) (e : Expr) : Expr :=
  if stride == 1 then e else .binary (e.site.token "*") e (.literalAt e.site stride)

structure SequencePlace where
  name : String
  indices : List Windows.Coordinate

/-- One logical result and its position in the issued call. -/
structure ResultPlace where
  target : Token
  position : Nat
  place : String
  first : String
  last : String

structure Grant where
  producer? : Option ResultPlace := none
  indices : List Windows.Coordinate
  bounds? : Option (Windows.Coordinate × Windows.Coordinate) := none
  bytes? : Option (Windows.Coordinate × Windows.Coordinate) := none
  endpoints? : Option ((Windows.Coordinate × Windows.Coordinate) × Surface.Frame.ChildLimit) := none
  opened? : Option String := none
  /-- Start and end of the earlier opening shared by these cuts. -/
  projection? : Option (String × String) := none
  /-- The result of an earlier window in this operand's indexed path. -/
  windowRoot? : Option String := none

def Grant.extent? (g : Grant) := g.bytes? <|> g.bounds?

structure NamedInput where
  formal : String
  actual : String
  read? : Option InputRead
  first : String
  ready : String
  grant? : Option Grant := none
  deriving Inhabited

def NamedInput.slot (x : NamedInput) := (x.grant?.bind Grant.opened?).getD x.actual

def NamedInput.opening (x : NamedInput) : String × String :=
  (x.grant?.bind Grant.projection?).getD
    (x.first, (x.grant?.bind Grant.bounds?).elim x.ready (·.1.first))

def InputRead.saved (r : InputRead) (arg : NamedInput) := (r.lent?.map Prod.fst).getD arg.actual

def NamedInput.bounds? (x : NamedInput) : Option String := do
  guard (x.grant?.bind Grant.opened?).isNone
  let (a,b) ← x.grant?.bind Grant.extent?
  return x.actual ++ "[" ++ a.saved ++ "," ++ b.saved ++ "]"

def components (e : Expr) : Option (List String) :=
  match e.members Token.text with
  | (.name n,keys) => some (n.text :: keys)
  | _ => none

def InputRead.origin (r : InputRead) := (r.place,r.access)

/-- A quoted root is one place even when its bytes contain a dot. -/
@[inline] def resolvedPath? [Monad m] (resolve : String → m String) (e : Expr) :
    m (Option (String × List String)) := do
  let some parts@(head :: tail) := components e | return none
  if Core.ByteLiterals.quoted head then return some (← resolve head,tail)
  let root :: fields := (← resolve (".".intercalate parts)).splitOn "." | return none
  return some (root,fields)

def PlaceScope.path? (scope : PlaceScope) (e : Expr) : Option (String × List String) :=
  Id.run (resolvedPath? (pure ∘ scope.names.place) e)

def PlaceScope.loan? (scope : PlaceScope) : Expr → Option (String × List String)
  | .unary op e => if op.text == "&" then scope.path? e else none
  | _ => none

def PlaceScope.shared? (scope : PlaceScope) (e : Expr) : Option String := do
  let (base,[]) ← scope.loan? e | none
  return base

theorem PlaceScope.shared_iff {s : PlaceScope} : s.shared? e = some n ↔ s.loan? e = some (n,[]) := by
  unfold shared?
  cases s.loan? e with
  | none => simp
  | some pair =>
    obtain ⟨b,fs⟩ := pair
    cases fs <;> simp

/-- A host accessor yields a value in a fresh slot. Its parent has no physical record path. -/
def PlaceScope.hostRecord (s : PlaceScope) (ty : String) : Bool :=
  (s.shapes.referent? ty).any fun shape => shape.layout matches .host ..

/-- Select a declared word from a nominal record path in the
    caller's lexical environment. -/
def PlaceScope.declaresWord (s : PlaceScope) (path : String × List String) :=
  !path.2.isEmpty && s.types[path.1]?.any fun ty =>
    !s.hostRecord ty && (s.shapes.project ty path.2).toOption.any s.shapes.isWord

def PlaceScope.field? (scope : PlaceScope) : Expr → Option (String × List String)
  | e@(.field ..) => (scope.path? e).filter scope.declaresWord
  | _ => none

def PlaceScope.observation (s : PlaceScope) (e : Expr) : Option (String × InputAccess) :=
  (s.word? e).map (·,none) <|> (s.loan? e).map (fun pair => (pair.1,some (.loan,pair.2))) <|>
    (s.field? e).map (fun pair => (pair.1,some (.field,pair.2)))

theorem PlaceScope.projected {scope : PlaceScope} (h : scope.field? e = some (n,fields)) :
    scope.observation e = some (n,some (.field,fields)) := by
  have ordinary : scope.word? e = none ∧ scope.loan? e = none := by
    unfold field? at h
    split at h
    · exact ⟨rfl,rfl⟩
    · contradiction
  simp [observation,ordinary.1,ordinary.2,h]

theorem PlaceScope.reference {scope : PlaceScope} (h : scope.loan? e = some (n,fields)) :
    scope.observation e = some (n,some (.loan,fields)) := by
  have plain : scope.word? e = none := by
    unfold loan? at h
    split at h
    · rfl
    · contradiction
  simp [observation,plain,h]

abbrev Observes (scope : PlaceScope) (es : List Expr) (xs : List NamedInput) :=
  ∀ pair ∈ es.zip xs, (scope.observation pair.1).all (fun key => pair.2.read?.map InputRead.origin == some key) = true

/-- A descriptor argument can lend a place through an explicit reference.
    It requires a grant for the entire referent. -/
def addressWindow? (e : Expr) : Option Expr := do
  let .window (.unary {text := "&",..} place) _ lo n := e | none
  guard (Surface.Frame.Callables.entireWindow lo n)
  return place

private def lendAddress? (v : Surface.Frame.Callables.InputViews) (formal : Option String) (e : Expr) : Option Expr := do
  let .unary {text := "&",..} place := e | none
  guard (components place).isSome
  let ty ← formal.bind v.calls.storageType?
  guard (ty.byteCarrier matches .bytes | .view false _ | .slice _)
  return Surface.Frame.Callables.fullWindow e

/-- A formal can receive a scalar read or a range lent from a buffer,
    child window or explicit address. Other addresses stay loans. -/
def frameArguments (windows : Surface.Frame.Callables.InputViews) (c : Surface.Frame.Callable)
    (complete : Bool) (es : List Expr) :=
  let fs := c.inputs
  if (fs.any (fun f => f.type.any windows.slice) ||
      es.any (· matches .window (.name ..) .. | .unary {text := "&",..} _)) && fs.length == es.length then
    fs.zipWith (fun f e =>
      (windows.cut? f.type e <|> windows.valuePlace? c complete f e <|> lendAddress? windows f.type e).getD e) es
  else es

structure Arguments where
  supplied : List Expr
  inferred : List Expr
  authored : List Expr
  forwarded : Forward argumentName supplied inferred authored
  buffers : Surface.Frame.Callables.InputViews
  callee : Surface.Frame.Callable
  complete : Bool
  expanded : List Expr
  elaborated : expanded = frameArguments buffers callee complete authored
  inputs : List NamedInput
  names : inputs.map NamedInput.formal = callee.inputs.map Source.Formal.name
  count : expanded.length = inputs.length
  scope : PlaceScope
  observations : Observes scope expanded inputs
  onRefusal : Option (List Surface.Frame.Close)
  residents : Array Surface.Frame.ResidentRow := #[]
  owners : List Surface.Frame.TemporaryOwner := []
  child? : Option Surface.Frame.ChildCall := none

abbrev Arguments.formals (a : Arguments) := a.callee.inputs

def Arguments.untilEntry (a : Arguments) := a.owners.map (·.toClose)

theorem Arguments.observed {xs : Arguments} {i : Nat} (eAt : xs.expanded[i]? = some e)
    (argAt : xs.inputs[i]? = some x) (known : xs.scope.observation e = some (key,fields)) :
    ∃ r, x.read? = some r ∧ r.place = key ∧ r.access = fields := by
  have at_ : (xs.expanded.zip xs.inputs)[i]? = some (e,x) := List.getElem?_zip_eq_some.mpr ⟨eAt,argAt⟩
  have ok := xs.observations _ (List.mem_of_getElem? at_)
  obtain ⟨r,hit,name⟩ := Option.map_eq_some'.mp
    (show x.read?.map InputRead.origin = some (key,fields) by simpa [known] using ok)
  exact ⟨r,hit,Prod.mk.inj name⟩

theorem Arguments.word {xs : Arguments} {i : Nat} (eAt : xs.expanded[i]? = some e)
    (argAt : xs.inputs[i]? = some x) (known : xs.scope.word? e = some n) :
    ∃ r, x.read? = some r ∧ r.place = n := by
  obtain ⟨r,hit,eq,_⟩ := Arguments.observed eAt argAt (key := n) (fields := none)
    (by simp [PlaceScope.observation,known])
  exact ⟨r,hit,eq⟩

def Arguments.row (xs : Arguments) := xs.inputs.map fun v => (v.formal,v.slot)

structure CallResult where
  formal : String
  held : String
  destination : String

structure Dropped where
  formal : String
  place : String

inductive Issue where
  | send (x : CallResult)
  | release (x : Dropped)

def Issue.role : Issue → String × Option String
  | .send x => (x.formal,some x.destination)
  | .release x => (x.formal,none)

structure CallOutputs where
  actions : List Issue
  /-- Staged words begin publication immediately after the call. -/
  first? : Option String
  last : String

def CallOutputs.places (s : CallOutputs) := s.actions.filterMap fun action =>
  match action with | .send x => some x | .release _ => none

def CallOutputs.drops (s : CallOutputs) := s.actions.filterMap fun action =>
  match action with | .release x => some x | .send _ => none

def CallOutputs.roles (s : Option CallOutputs) := (s.map (·.actions.map Issue.role)).getD []

def CallOutputs.names (s : CallOutputs) := s.places.map CallResult.formal
def CallOutputs.results (s : CallOutputs) := s.places.map CallResult.destination

structure InvocationPlan where
  target : Token
  symbol : String
  signature : ChildForward.Signature
  arguments : Arguments
  success : CallOutputs
  failure? : Option CallOutputs
  first : String
  last : String

def InvocationPlan.resultPlace? (p : InvocationPlan) (receiver : String) : Option ResultPlace := do
  let [out] := p.success.places | none
  guard (Text.before receiver '.' == out.destination)
  let pos := p.signature.formals.findIdx (·.name == out.formal)
  return ⟨p.target,pos,out.destination,p.first,p.last⟩

def InvocationPlan.outputs (site : InvocationPlan) (ok : Bool) := if ok then some site.success else site.failure?

end Vive.Compiler.Correspondence.Framed
