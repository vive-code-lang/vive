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
  match Surface.Frame.wordConstant? x.term with
  | some n => pure (toString n)
  | none => x.readAs none (some "word") >>= boolWord x.term.site

def Input.conditionInput (x : Input) : Read String := do
  if Surface.Frame.booleanSyntax x.term then return ← x.wordInput
  let src ← x.readAs none (some "bool")
  unless ← boolPlace src do throw "expected a bool condition"
  boolWord x.term.site src

def Input.coordinateInput (x : Input) : Read String := do
  let src ← x.wordInput
  unless (← typeOf src).any (← read).source.environment.shapes.fixedInteger do return src
  let dst ← temporary
  castInto x.term.site dst src
  return dst

private def booleanPeer (other : Input) (dst : Option String) : Read (Option (String × Core.IntDomain)) := do
  let sign := Surface.Frame.literalSign? other.term
  let peer ← if sign.isSome || Surface.Frame.booleanSyntax other.term then pure "bool" else other.numberType
  let target ← if peer == "bool" then pure (← dst.mapM typeOf).join else pure (some peer)
  let some name := target <|> if sign == some true then some "i64" else none | return none
  let some t := (← read).source.environment.shapes.scalar? name | return none
  if t.intDomain?.isNone then return none
  let some domain := (Surface.Frame.scalarFit .boolean t false).promotion? | throw "incompatible Boolean peer"
  return some (name,domain)

def Input.number (x other : Input) (dst : Option String) : Read String := do
  let ctx ← read
  let resolve := fun t : Token => do return ctx.numericConstructor? {t with text := ← liftM (ctx.targetAt t)}
  if let some n ← ctx.source.environment.shapes.immediate? resolve nameType x.term other.term then
    return toString n
  if let some n := Surface.Frame.wordConstant? x.term then
    unless Surface.Frame.contextualInteger other.term || (Surface.Frame.wordConstant? other.term).isSome do
      if (← other.numberType) == "word" then return toString n
  if (x.term matches .field ..) && !mayWrite other.term then
    if let some fields := components x.term then
      let place ← name (".".intercalate fields)
      if let some (.array ..) := (← typeOf place).bind (← read).calls.comparableSequence? then
        return place
  if Surface.Frame.booleanSyntax x.term then
    return ← boolWord x.term.site (← x.readAs none ((← booleanPeer other dst).map Prod.fst))
  let explicit := Surface.Frame.contextualFloat x.term || (← (operandContext ctx (← get)).contextualCall x.term)
  if explicit || (Surface.Frame.decimalAtom? x.term).isSome then
    let target := (← dst.mapM floatPlace?).join
    if explicit then
      if let some ty := target then return ← x.eval (some (← temporary ty))
    let peer ← other.numberType
    if let some peer := (← read).source.environment.shapes.floatName? peer then return ← x.eval (some (← temporary (target.getD peer)))
  if let some n := Surface.Frame.negatedInteger? x.term then
    if (← fixedDestination? dst).isSome ||
        (!Surface.Frame.integerAtom other.term && (← fixed (← other.numberType))) then
      return "-" ++ toString n
    return ← if dst.isSome then x.wordInput else x.word
  if !Surface.Frame.integerAtom x.term && Surface.Frame.contextualInteger x.term then
    let ty ← if dst.isSome && Surface.Frame.contextualInteger other.term then pure (← dst.mapM typeOf).join
      else pure (some (← other.numberType))
    if let some t := ty.filter (← read).source.environment.shapes.fixedInteger then
      return ← x.eval (some (← temporary t))
  let src ← x.numberInput false
  unless ← boolPlace src do return src
  let some (ty,domain) ← booleanPeer other dst | boolWord x.term.site src
  let out ← temporary ty
  integerInto x.term.site (some domain) out src
  return out

def Input.pair (a b : Input) (dst : Option String := none) (compared := false)
    (mixed := false) (shifted := false) : Read (String × String) := do
  if shifted then
    let held ← holdBefore a.term (← a.number a dst) b.term
    let count ← b.numberInput
    consumes [held]
    return (held.saved, count)
  if (compared || dst.isNone) && Surface.Frame.signedLiterals a.term b.term then
    let first ← a.eval (some (← temporary "i64"))
    return (first, ← b.number a (some first))
  let input := fun (x other : Input) => do
    if compared then
      if ← (← read).source.environment.shapes.wordTest (fun _ => x.typeHint) x.term other.term then return ← x.wordInput
    x.number other dst
  let held ← holdBefore a.term (← input a b) b.term
  let y ← if mixed && (b.term matches .field .. | .index ..) then
      let ty ← typeOf held.saved
      if ty == some "word" then b.wordInput
      else boolWord b.term.site (← b.readAs none ty)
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

private def wordOperands (lhs rhs : String) : Read Bool := do
  for x in [lhs,rhs] do
    unless x.toNat?.isSome || (← typeOf x).any (← read).source.environment.shapes.isWord do return false
  return true

private def observe (operator lhs rhs : String) (route : Surface.Frame.Alternatives) (negate := false) :
    Read (Option Condition.Words) := do
  unless ← wordOperands lhs rhs do return none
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

abbrev SelectWord := Option String → Nat → Nat → Read String

def Test.select (readTest : Read Test) : SelectWord := fun dst yes no => do
  let test ← readTest
  let out ← result dst
  let boolean ← boolPlace out
  let (op, x, y) ← operands test.site test.cmp test.lhs test.rhs boolean
  let (pass, fail) := if test.cmp.reversed then (no, yes) else (yes, no)
  if op == "str-eq" then
    let eq : Decision := fun ctx =>
      let (yes, no) := successors ctx
      effect test.site op [x, y] (.branch yes no)
    let value := fun n => if boolean then assignBool test.site dst (n != 0) else put test.site (some out) (toString n)
    alternatives test.site eq (value pass) (value fail)
    return out
  if boolean && !(← wordOperands test.lhs test.rhs) then
    if pass == 0 && op != "eq" then
      effect test.site (if op == "lt" then "int.le" else "int.lt") [out,y,x]
    else
      effect test.site ("int." ++ op) [out,x,y]
      if pass == 0 then
        let one ← temporary "bool"
        effect test.site "bool-set" [one,"true"]
        effect test.site "bool-xor" [out,out,one]
    return out
  let target ← if boolean then temporary else pure out
  predicate test.written test.lhs test.rhs (.select target yes no)
  effect test.site ("select." ++ op) [target, x, y, toString pass, toString fail]
  if boolean then effect test.site "int.eq" [out,target,"1"]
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
  selectWord : SelectWord
  inspect : Inspect
  coordinates : Array Input := #[]
  element? : Option Input := none
  scalarWindow? : Option (Read (Option Input)) := none
  path? : Option (ResultPath Term) := none

def Term.branch (t : Term) : Decision := inspectCondition t.term t.inspect

def scalarInput (input : Input) : Term :=
  let test := Test.boolean input
  {toInput := input, selectWord := Test.select test, inspect := inspectTest input.term test}

def scalar (e : Expr) (eval : Option String → Read String) : Term :=
  scalarInput {term := e, eval}

def contextualScalar (e : Expr) (receive : Option String → Option String → Read String) : Term :=
  scalarInput {term := e, eval := receive none, produce? := some (fun ty => receive ty none)}

private def predicateTerm (e : Expr) (inspect : Inspect) (selectWord : SelectWord) : Term :=
  let eval := fun (dst : Option String) => do
    let some out := dst | return ← selectWord none 1 0
    match (← typeOf out).bind (← read).source.environment.shapes.predicateForm? with
    | none => return ← selectWord dst 1 0
    | some .literals =>
      if ← boolPlace out then return ← selectWord dst 1 0
      alternatives e.site (inspectCondition e inspect) (assignBool e.site dst true) (assignBool e.site dst false)
    | some .bits => effect e.site "int.bits" [out,← selectWord none 1 0]
    return out
  {term := e, eval, inspect, selectWord}

private def planned (e : Expr) (inspect : Inspect) : Term :=
  predicateTerm e inspect fun dst yes no => do
    let out ← result dst
    let boolean ← boolPlace out
    let emit := fun n : Nat => if boolean then assignBool e.site dst (n != 0) else put e.site (some out) (toString n)
    alternatives e.site (inspectCondition e inspect) (emit yes) (emit no)
    return out

def decision (e : Expr) (branch : Decision) : Term :=
  planned e (inspectOperand e fun ctx => do branch ctx; return none)

def compareTerms (e : Expr) (token : Token) (cmp : Comparison) (a b : Input) : Term :=
  let test : Read Test := do
    let (x, y) ← a.pair b none true
    return ⟨token.toSite, token.text, cmp, x, y⟩
  predicateTerm e (inspectTest e test) (Test.select test)

def negation (e : Expr) (arg : Term) : Term :=
  predicateTerm e (fun ctx => arg.inspect (.negate ctx)) fun dst yes no => arg.selectWord dst no yes

def shortCircuit (e : Expr) (both : Bool) (a b : Term) : Term :=
  planned e fun ctx => do
    let next ← label
    let left ← a.inspect (if both then .both next ctx else .either next ctx)
    mark e.site next
    return left ++ (← b.inspect ctx)

def conditional (site : Site) (test : Term) (yes no : Input) (out : String) : Read String := do
  if let (.literal _ a, .literal _ b) := (yes.term, no.term) then
    if (← typeOf out).any (← read).source.environment.shapes.isWord then
      return ← test.selectWord (some out) a b
  alternatives site test.branch (yes.readAs (some out)) (no.readAs (some out))
  return out

end Vive.Compiler.Correspondence.Framed
