-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Views
import Vive.Compiler.Correspondence.Framed.Places
import Vive.Compiler.Correspondence.Framed.Names
import Vive.Compiler.Correspondence.Script
import Vive.Surface.Frame.CallScope.Views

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

def Grant.extent? (g : Grant) := g.bytes? <|> g.bounds?

structure NamedInput where
  formal : String
  actual : String
  read? : Option InputRead
  first : String
  ready : String
  grant? : Option Grant := none

def NamedInput.bounds? (x : NamedInput) : Option String := do
  let (a,b) ← x.grant?.bind Grant.extent?
  return x.actual ++ "[" ++ a.saved ++ "," ++ b.saved ++ "]"

def components : Expr → Option (List String)
  | .name n => some [n.text]
  | .field base f => (components base).map (· ++ [f.text])
  | _ => none

def InputRead.origin (r : InputRead) := (r.place,r.access)

def PlaceScope.path? (scope : PlaceScope) (e : Expr) : Option (String × List String) := do
  let parts ← components e
  let root::fields := (scope.names.place (".".intercalate parts)).splitOn "." | none
  return (root,fields)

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

/-- Select a declared word from a nominal record path in the
    caller's lexical environment. -/
def PlaceScope.declaresWord (s : PlaceScope) (path : String × List String) :=
  !path.2.isEmpty && s.types[path.1]?.any fun ty => (s.shapes.project ty path.2).toOption.any s.shapes.isWord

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

/-- Resolve implicit whole-buffer cuts after aligning the authored and
    forwarded positions. Grants then check the ordinary window expression. -/
def bufferArguments (windows : Surface.Frame.Callables.BufferWindows) (fs : List Source.Formal) (es : List Expr) :=
  if fs.any (fun f => f.type.any windows.slice) && fs.length == es.length then
    fs.zipWith (fun f e => (windows.cut? f.type e).getD e) es
  else es

structure Arguments where
  supplied : List Expr
  inferred : List Expr
  authored : List Expr
  forwarded : Forward argumentName supplied inferred authored
  formals : List Source.Formal
  buffers : Surface.Frame.Callables.BufferWindows
  expanded : List Expr
  elaborated : expanded = bufferArguments buffers formals authored
  inputs : List NamedInput
  names : inputs.map NamedInput.formal = formals.map Source.Formal.name
  count : expanded.length = inputs.length
  scope : PlaceScope
  observations : Observes scope expanded inputs
  onRefusal : Option (List Surface.Frame.Close)
  residentIndices : List String := []
  dispatch? : Option String := none

/-- A logical invocation samples each value in source order. A complete
    frame computes its expressions and bounds in source order, then reads
    bare slots at dispatch. Its physical row keeps declaration order. -/
def Arguments.evaluationOrder (a : Arguments) : List NamedInput :=
  match a.dispatch? with
  | none => a.inputs
  | some at_ => a.inputs.filter (·.first != at_) ++ a.inputs.filter (·.first == at_)

@[simp] theorem Arguments.mem_evaluationOrder {a : Arguments} :
    x ∈ a.evaluationOrder ↔ x ∈ a.inputs := by
  unfold evaluationOrder
  cases a.dispatch? with
  | none => rfl
  | some at_ => by_cases h : x.first = at_ <;> simp [h]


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

def Arguments.row (xs : Arguments) := xs.inputs.map fun v => (v.formal,v.actual)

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
  first : String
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
  signature : Source.Signature
  arguments : Arguments
  success : CallOutputs
  failure? : Option CallOutputs
  first : String
  last : String

def InvocationPlan.resultPlace? (p : InvocationPlan) (receiver : String) : Option ResultPlace := do
  let [out] := p.success.places | none
  guard ((receiver.splitOn ".").head? == some out.destination)
  let pos := p.signature.formals.findIdx (·.name == out.formal)
  return ⟨p.target,pos,out.destination,p.first,p.last⟩

def InvocationPlan.outputs (site : InvocationPlan) (ok : Bool) := if ok then some site.success else site.failure?

end Vive.Compiler.Correspondence.Framed
