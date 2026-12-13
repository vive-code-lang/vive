-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Scalars
import Vive.Compiler.Correspondence.Framed.Inputs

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

def Input.wordInput (x : Input) : Read String :=
  x.readAs none (some "word") >>= boolWord x.term.site

def Input.conditionInput (x : Input) : Read String := do
  if Surface.Frame.booleanSyntax x.term then return ← x.wordInput
  let src ← x.readAs none (some "bool")
  unless ← boolPlace src do throw "expected a bool condition"
  boolWord x.term.site src

def Input.coordinateInput (x : Input) : Read String := do
  let src ← x.wordInput
  unless (← typeOf src).any (← read).source.environment.shapes.canBeNegative do return src
  let dst ← temporary
  integerInto x.term.site none dst src
  return dst

def Input.number (x other : Input) (dst : Option String) : Read String := do
  if (x.term matches .field ..) && !mayWrite other.term then
    if let some fields := components x.term then
      let place ← name (".".intercalate fields)
      if let some (.array ..) := (← typeOf place).bind (← read).calls.comparableSequence? then
        return place
  let explicit := contextualFloat (← read) x.term
  if explicit || (Surface.Frame.decimalAtom? x.term).isSome then
    let target := (← dst.mapM floatPlace?).join
    if explicit then
      if let some ty := target then return ← x.eval (some (← temporary ty))
    let peer ← other.typeHint true
    if let some peer := (← read).source.environment.shapes.floatName? peer then return ← x.eval (some (← temporary (target.getD peer)))
  if let some n := Surface.Frame.negatedInteger? x.term then
    if (← fixedDestination? dst).isSome ||
        (!Surface.Frame.integerAtom other.term && (← fixed (← other.typeHint true))) then
      return "-" ++ toString n
    return ← if dst.isSome then x.wordInput else x.word
  if !Surface.Frame.integerAtom x.term && Surface.Frame.contextualInteger x.term then
    let ty ← if Surface.Frame.contextualInteger other.term then pure (← dst.mapM typeOf).join
      else pure (some (← other.typeHint true))
    if let some t := ty.filter (← read).source.environment.shapes.fixedInteger then
      return ← x.eval (some (← temporary t))
  x.word

def Input.pair (a b : Input) (dst : Option String := none) (compared := false)
    (mixed := false) (shifted := false) : Read (String × String) := do
  if shifted then
    let held ← holdBefore a.term (← a.number a dst) b.term
    let count ← b.word
    consumes [held]
    return (held.saved, count)
  if (compared || dst.isNone) && Surface.Frame.signedLiterals a.term b.term &&
      (← read).source.body.logical.isSome then
    let first ← a.eval (some (← temporary "i64"))
    return (first, ← b.number a (some first))
  let input := fun (x other : Input) => do
    if compared then
      if ← (← read).source.environment.shapes.wordTest (fun _ => x.typeHint) x.term other.term then return ← x.wordInput
    x.number other dst
  let held ← holdBefore a.term (← input a b) b.term
  let y ← if mixed && (b.term matches .field .. | .index ..) then
      boolWord b.term.site (← b.readAs none (← typeOf held.saved))
    else input b a
  consumes [held]
  return (held.saved, y)

def inputValues (xs : List Input) (operand : Input → Read String := Input.wordInput) : Read (List String) := do
  let ctx ← read
  let mut remaining := xs.countP fun x => ctx.editsInput x.term
  let mut reads := #[]
  for x in xs do
    if ctx.editsInput x.term then remaining := remaining - 1
    reads := reads.push (← hold x.term (← operand x) (remaining != 0))
  consumes reads.toList
  return reads.toList.map (·.saved)

def assignBool (site : Site) (dst : Option String) (b : Bool) : Read String := do
  if let some d := dst then
    if ← boolPlace d then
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

private def observe (operator lhs rhs : String) (route : Surface.Frame.Alternatives) (negate := false) :
    Read (Option Condition.Words) := do
  for x in [lhs, rhs] do
    unless x.toNat?.isSome || (← typeOf x).any (← read).source.environment.shapes.isWord do return none
  let s ← get
  let p := Surface.Frame.Predicate.mk operator negate lhs rhs s.program.commands.size route
  set {s with program := {s.program with predicates := s.program.predicates.push p}}
  return some ⟨operator,lhs,rhs,⟨s.scope.names,s.types,(← read).source.environment.shapes⟩⟩

def predicate (operator lhs rhs : String) (route : Surface.Frame.Alternatives) (negate := false) : Read Unit := do
  discard <| observe operator lhs rhs route negate

structure Test where
  site : Site
  written : String
  cmp : Comparison
  lhs : String
  rhs : String

def Test.boolean (input : Input) : Read Test :=
  return ⟨input.term.site, "!=", ⟨.eq, false, true⟩, ← input.conditionInput, "0"⟩

abbrev Probe := (String × Bool) × Option Condition.Words

def Test.route (test : Test) (ctx : Route) : Read Probe := do
  let (yes, no) := successors ctx
  let (op, x, y) ← operands test.site test.cmp test.lhs test.rhs
  let at_ ← checkpoint test.site
  let words ← observe test.written test.lhs test.rhs (.condition ctx)
  let (first, second) := if test.cmp.reversed then (no, yes) else (yes, no)
  effect test.site op [x, y] (.branch first second)
  return ((at_,test.cmp.reversed),words)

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

def inspectOperand (e : Expr) (action : Route → Read (Option Probe)) : Inspect := fun ctx => do
  let s ← get
  let scope : PlaceScope := ⟨s.scope.names,s.types,(← read).source.environment.shapes⟩
  let first ← checkpoint e.site
  let at_ ← action ctx
  let last ← checkpoint e.site
  let words := (at_.bind Prod.snd).map fun w => {w with scope}
  return [⟨first,last,at_.map Prod.fst,words⟩]

theorem inspectOperand_scope
    (read_ : ((inspectOperand e action route).run ctx).run state = .ok (row,final_)) :
    ∃ atom, row = [atom] ∧ ∀ w, atom.words? = some w → w.scope = ⟨state.scope.names,state.types,ctx.source.environment.shapes⟩ := by
  obtain ⟨⟨_,_⟩,_,rest⟩ := Core.Result.bind_ok read_
  obtain ⟨⟨value,_⟩,_,rest⟩ := Core.Result.bind_ok rest
  obtain ⟨⟨_,_⟩,_,eq⟩ := Core.Result.bind_ok rest
  cases eq
  refine ⟨_,rfl,?_⟩
  intro w found
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp found
  rfl

private def inspectTest (e : Expr) (test : Read Test) : Inspect :=
  inspectOperand e fun ctx => do return some (← (← test).route ctx)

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
  scalarWindow? : Option (Read (Option Input)) := none
  path? : Option (ResultPath Term) := none

def Term.branch (t : Term) : Decision := inspectCondition t.term t.inspect

def scalarInput (input : Input) : Term :=
  let test := Test.boolean input
  {toInput := input, test, inspect := inspectTest input.term test}

def scalar (e : Expr) (eval : Option String → Read String) : Term :=
  scalarInput {term := e, eval}

def contextualScalar (e : Expr) (receive : Option String → Option String → Read String)
    (word? : Option String → Read (Option String) := fun _ => pure none) : Term :=
  scalarInput {term := e, eval := receive none, produce? := some ⟨fun ty => receive ty none, word?⟩}

private def predicateValue (e : Expr) (inspect : Inspect) (ordinary : Option String → Read String)
    (dst : Option String) : Read String := do
  let some out := dst | return ← ordinary none
  match (← typeOf out).bind (← read).source.environment.shapes.predicateForm? with
  | none => ordinary dst
  | some .literals => materialize e.site (inspectCondition e inspect) dst
  | some .bits =>
    effect e.site "int.bits" [out,← ordinary none]
    return out

private def planned (e : Expr) (inspect : Inspect) : Term :=
  let eval := predicateValue e inspect (materialize e.site (inspectCondition e inspect))
  {scalar e eval with inspect}

def decision (e : Expr) (branch : Decision) : Term :=
  planned e (inspectOperand e fun ctx => do branch ctx; return none)

def compareTerms (e : Expr) (token : Token) (cmp : Comparison) (a b : Input) : Term :=
  let test : Read Test := do
    let (x, y) ← a.pair b none true
    return ⟨token.toSite, token.text, cmp, x, y⟩
  let inspect := inspectTest e test
  let eval := predicateValue e inspect fun dst => do
    (← test).select dst 1 0
  {toInput := {term:=e,eval}, test, inspect}

def negation (e : Expr) (arg : Term) : Term :=
  let inspect := fun ctx => arg.inspect (.negate ctx)
  let eval := predicateValue e inspect fun dst => do
    let zero := Test.mk e.site "==" ⟨.eq, false, false⟩ (← arg.toInput.conditionInput) "0"
    zero.select dst 1 0
  {scalar e eval with inspect}

def shortCircuit (e : Expr) (both : Bool) (a b : Term) : Term :=
  planned e fun ctx => do
    let next ← label
    let left ← a.inspect (if both then .both next ctx else .either next ctx)
    mark e.site next
    return left ++ (← b.inspect ctx)

def conditional (site : Site) (test : Term) (yes no : Input) (dst : Option String)
    (checked := false) : Read String := do
  let out ← result dst
  if let (.literal _ a, .literal _ b) := (yes.term, no.term) then
    if (← typeOf out).any (← read).source.environment.shapes.isWord then
      return ← (← test.test).select (some out) a b
  alternatives site test.branch (yes.payload out checked) (no.payload out checked)
  return out

end Vive.Compiler.Correspondence.Framed
