-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Places
import Vive.Compiler.Correspondence.Framed.Names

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

def argumentName : Expr → String
  | .name n => n.text
  | _ => ""

structure InputRead where
  place : String
  first : String

structure NamedInput where
  formal : String
  actual : String
  read? : Option InputRead

abbrev ReadsWords (scope : PlaceScope) (es : List Expr) (xs : List NamedInput) :=
  ∀ pair ∈ es.zip xs, (scope.word? pair.1).all (fun k => pair.2.read?.map InputRead.place == some k) = true

structure Arguments where
  supplied : List Expr
  inferred : List Expr
  expanded : List Expr
  forwarded : Forward argumentName supplied inferred expanded
  formals : List Source.Formal
  inputs : List NamedInput
  names : inputs.map NamedInput.formal = formals.map Source.Formal.name
  count : expanded.length = inputs.length
  scope : PlaceScope
  words : ReadsWords scope expanded inputs

theorem Arguments.word {xs : Arguments} {i : Nat} (eAt : xs.expanded[i]? = some e)
    (argAt : xs.inputs[i]? = some x) (known : xs.scope.word? e = some n) :
    ∃ r, x.read? = some r ∧ r.place = n := by
  have at_ : (xs.expanded.zip xs.inputs)[i]? = some (e,x) := List.getElem?_zip_eq_some.mpr ⟨eAt,argAt⟩
  have ok := xs.words _ (List.mem_of_getElem? at_)
  exact Option.map_eq_some'.mp (show x.read?.map InputRead.place = some n by simpa [known] using ok)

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

def InvocationPlan.outputs (site : InvocationPlan) (ok : Bool) := if ok then some site.success else site.failure?

end Vive.Compiler.Correspondence.Framed
