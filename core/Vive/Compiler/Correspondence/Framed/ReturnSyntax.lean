-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Phrases
import Vive.Compiler.Correspondence.Framed.Names

/-! A written exit retains the original operands. For a logical tuple
    each output names three places, the value at evaluation, its saved
    copy during subsequent evaluations, and the final destination. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr)

structure ReturnedPlace where
  place : String
  saved : String
  destination : String
  readAt : String
  commitAt : String

def exitNames (e : Surface.Frame.LogicalExits) (ok : Bool) := if ok then e.success else e.failure

abbrev ExitScope := PlaceScope

/-- A scalar identity or word literal denotes its original operand.
    Computed results are observed once their expression has finished. -/
def ExitScope.origin (scope : ExitScope) (e : Expr) (dst : String) : Option String :=
  let word := scope.types[dst]? == some "word"
  match e with
  | .name t =>
    let src := scope.names.place t.text
    if src == dst || (word && scope.types[src]? == some "word") then some src else none
  | .literal _ v => if word then some (toString v) else none
  | .boolean _ v => if word then some (if v then "1" else "0") else none
  | _ => none

abbrev ExitScope.Agrees (scope : ExitScope) (es : List Expr) (xs : List ReturnedPlace) :=
  ∀ p ∈ es.zip xs, (scope.origin p.1 p.2.destination).all (· == p.2.place) = true

structure Returned (ok : Bool) (es : List Expr) where
  exits : Surface.Frame.LogicalExits
  values : List ReturnedPlace
  names : values.map ReturnedPlace.destination = exitNames exits ok
  arity : es.length = values.length
  scope : ExitScope
  operands : scope.Agrees es values
  last : String

structure TupleReturn where
  spec : Bool × List Expr
  result : Returned spec.1 spec.2

def Statement.tuple? : Statement → Option (Bool × List Expr)
  | .returnValues ok (a :: b :: tail) => some (ok,a :: b :: tail)
  | _ => none

/-- A single expression returning to several declared destinations
    is a call binding. A single expression for one named result
    publishes that operand directly. -/
def Statement.results? (declared : Option Surface.Frame.LogicalExits) : Statement → Option (Bool × List Expr)
  | .returnValues ok [e] => if ((declared.map (exitNames · ok)).getD []).length = 1 then some (ok,[e]) else none
  | s => s.tuple?

def writtenExit (phrase : Phrase) :=
  phrase.head?.any fun t => Surface.Frame.Logical.Layout.Line.exitWord t.val.text

structure ReturnSite where
  header : Phrase
  parser : SyntaxContext
  declared? : Option Surface.Frame.LogicalExits
  tuple? : Option TupleReturn
  parses : (Statement.parse parser header).map (Statement.results? declared?) = .ok (tuple?.map TupleReturn.spec)

private theorem ReturnSite.emitted (site : ReturnSite)
    (h : (Statement.parse site.parser site.header).map (Statement.results? site.declared?) = .ok (some (ok,es))) :
    ∃ result : Returned ok es, site.tuple? = some ⟨(ok,es),result⟩ := by
  have link := site.parses.symm.trans h
  obtain ⟨⟨spec,r⟩,found,eq⟩ := Option.map_eq_some'.mp (Except.ok.inj link)
  change spec = (ok,es) at eq
  cases eq
  exact ⟨r,found⟩

theorem ReturnSite.tuple (site : ReturnSite)
    (parsed : Statement.parse site.parser site.header = .ok (.returnValues ok (a :: b :: tail))) :
    ∃ result : Returned ok (a :: b :: tail), site.tuple? = some ⟨(ok,a :: b :: tail),result⟩ := by
  apply site.emitted
  rw [parsed]
  rfl

theorem ReturnSite.singleton (site : ReturnSite)
    (one : site.declared?.map (exitNames · ok) = some [dst])
    (parsed : Statement.parse site.parser site.header = .ok (.returnValues ok [e])) :
    ∃ result : Returned ok [e], site.tuple? = some ⟨(ok,[e]),result⟩ := by
  apply site.emitted
  simp [parsed,Statement.results?,one,Except.map]

theorem Returned.operand {i : Nat} (r : Returned ok es)
    (eAt : es[i]? = some e) (vAt : r.values[i]? = some v) (known : r.scope.origin e v.destination = some src) :
    v.place = src := by
  have at_ : (es.zip r.values)[i]? = some (e,v) := List.getElem?_zip_eq_some.mpr ⟨eAt,vAt⟩
  have h := r.operands _ (List.mem_of_getElem? at_)
  exact (show src = v.place by simpa [known] using h).symm

end Vive.Compiler.Correspondence.Framed
