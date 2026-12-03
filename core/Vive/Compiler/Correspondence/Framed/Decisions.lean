-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Scalars
import Vive.Compiler.Correspondence.Framed.CallResults

/-! A condition may produce a word or feed a control-flow edge.
    Its two continuations describe the enclosing short-circuit context. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token Site Comparison)

abbrev Route := Surface.Frame.BooleanContext String

def successors : Route → String × String
  | .result yes no => (yes, no)
  | .negate outer => (successors outer).swap
  | .both rhs outer => (rhs, (successors outer).2)
  | .either rhs outer => ((successors outer).1, rhs)

def Input.word (x : Input) : Read String :=
  x.eval none >>= boolWord x.term.site

def Input.number (x : Input) (other : Expr) (dst : Option String) : Read String := do
  if decimals x.term then
    if let some ty := (← dst.mapM floatPlace?).join then return ← x.eval (some (← temporary ty))
    if (← typeFor other) == "f32" then return ← x.eval (some (← temporary "f32"))
  if let some lit := negative? x.term then
    if (← fixedDestination? dst).isSome || (← fixed (← typeFor other)) then return lit
  x.word

def Input.pair (a b : Input) (dst : Option String := none) : Read (String × String) := do
  let held ← holdBefore a.term (← a.number b.term dst) b.term
  let y ← b.number a.term dst
  consumes [held]
  return (held.saved, y)

def inputWords (xs : List Input) : Read (List String) := do
  let mut remaining := xs.countP fun x => mayWrite x.term
  let mut reads := #[]
  for x in xs do
    if mayWrite x.term then remaining := remaining - 1
    reads := reads.push (← hold x.term (← x.word) (remaining != 0))
  consumes reads.toList
  return reads.toList.map (·.saved)

def assignBool (site : Site) (dst : Option String) (b : Bool) : Read String := do
  if let some d := dst then
    if (← typeOf d) == some "bool" then
      effect site "bool-set" [d, toString b]
      return d
  put site dst (if b then "1" else "0")

abbrev Decision := Route → Read Unit

def alternatives (site : Site) (test : Decision) (yes no : Read String) : Read Unit := do
  let a ← label
  let b ← label
  let join ← label
  test (.result a b)
  mark site a
  discard yes
  goto site join
  mark site b
  discard no
  mark site join

def materialize (site : Site) (test : Decision) (dst : Option String) : Read String := do
  let out ← result dst
  alternatives site test (assignBool site (some out) true) (assignBool site (some out) false)
  return out

def predicate (operator lhs rhs : String) (route : Surface.Frame.Alternatives) (negate := false) : Read Unit := do
  for x in [lhs, rhs] do
    unless x.toNat?.isSome || (← typeOf x) == some "word" do return
  let s ← get
  let p := Surface.Frame.Predicate.mk operator negate lhs rhs s.program.commands.size route
  set {s with program := {s.program with predicates := s.program.predicates.push p}}

structure Test where
  site : Site
  written : String
  cmp : Comparison
  lhs : String
  rhs : String

def Test.nonzero (input : Input) : Read Test :=
  return ⟨input.term.site, "!=", ⟨.eq, false, true⟩, ← input.word, "0"⟩

def Test.route (test : Test) (ctx : Route) : Read (String × Bool) := do
  let (yes, no) := successors ctx
  let (op, x, y) ← operands test.site test.cmp test.lhs test.rhs
  let at_ ← checkpoint test.site
  predicate test.written test.lhs test.rhs (.condition ctx)
  let (first, second) := if test.cmp.reversed then (no, yes) else (yes, no)
  effect test.site op [x, y] (.branch first second)
  return (at_,test.cmp.reversed)

def Test.select (test : Test) (dst : Option String) (yes no : Nat) : Read String := do
  let out ← result dst
  let (op, x, y) ← operands test.site test.cmp test.lhs test.rhs
  let (pass, fail) := if test.cmp.reversed then (no, yes) else (yes, no)
  predicate test.written test.lhs test.rhs (.select out yes no)
  if op == "str-eq" then
    let eq : Decision := fun ctx =>
      let (yes, no) := successors ctx
      effect test.site op [x, y] (.branch yes no)
    alternatives test.site eq (put test.site (some out) (toString pass)) (put test.site (some out) (toString fail))
    return out
  effect test.site ("select." ++ op) [out, x, y, toString pass, toString fail]
  return out

abbrev Inspect := Route → Read (List (Condition.Atom String))

private def scan (e : Expr) (action : Route → Read (Option (String × Bool))) : Inspect := fun ctx => do
  let first ← checkpoint e.site
  let at_ ← action ctx
  let last ← checkpoint e.site
  return [⟨first,last,at_⟩]

private def inspectTest (e : Expr) (test : Read Test) : Inspect :=
  scan e fun ctx => do return some (← (← test).route ctx)

def inspectCondition (e : Expr) (inspect : Inspect) : Decision := fun ctx => do
  let atoms ← inspect ctx
  let (yes,no) := successors ctx
  modify fun s => {s with program := {s.program with conditions := s.program.conditions.push ⟨e,atoms,yes,no⟩}}

/-- Three observations of one source expression. The literal arms of an
    if-expression can be selected by its predicate in a single action. -/
structure Term extends Input where
  test : Read Test
  inspect : Inspect
  coordinates : Array Input := #[]
  element? : Option Input := none

def Term.branch (t : Term) : Decision := inspectCondition t.term t.inspect

def scalar (e : Expr) (eval : Option String → Read String) : Term :=
  let input := Input.mk e eval none
  let test := Test.nonzero input
  {toInput := input, test, inspect := inspectTest e test}

private def planned (e : Expr) (inspect : Inspect) : Term :=
  {scalar e (materialize e.site (inspectCondition e inspect)) with inspect}

def decision (e : Expr) (branch : Decision) : Term :=
  planned e (scan e fun ctx => do branch ctx; return none)

def compareTerms (e : Expr) (token : Token) (cmp : Comparison) (a b : Input) : Term :=
  let test : Read Test := do
    let (x, y) ← a.pair b
    return ⟨token.toSite, token.text, cmp, x, y⟩
  let inspect := inspectTest e test
  let eval := fun dst => do
    if (← dst.mapM typeOf).join == some "bool" then return ← materialize e.site (inspectCondition e inspect) dst
    (← test).select dst 1 0
  {toInput := ⟨e, eval, none⟩, test, inspect}

def negation (e : Expr) (arg : Term) : Term :=
  let inspect := fun ctx => arg.inspect (.negate ctx)
  let eval := fun dst => do
    if (← dst.mapM typeOf).join == some "bool" then return ← materialize e.site (inspectCondition e inspect) dst
    let zero := Test.mk e.site "==" ⟨.eq, false, false⟩ (← arg.toInput.word) "0"
    zero.select dst 1 0
  {scalar e eval with inspect}

def shortCircuit (e : Expr) (both : Bool) (a b : Term) : Term :=
  planned e fun ctx => do
    let next ← label
    let left ← a.inspect (if both then .both next ctx else .either next ctx)
    mark e.site next
    return left ++ (← b.inspect ctx)

def conditional (site : Site) (test : Term) (yes no : Input) (dst : Option String) : Read String := do
  let out ← result dst
  if let (.literal _ a, .literal _ b) := (yes.term, no.term) then
    return ← (← test.test).select (some out) a b
  alternatives site test.branch (yes.eval (some out)) (no.eval (some out))
  return out

end Vive.Compiler.Correspondence.Framed
