-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Scalars
import Vive.Compiler.Correspondence.Framed.Inputs

/-! A condition may produce a word or feed a control-flow edge.
    Its two continuations describe the enclosing short-circuit context. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token Site Comparison)

abbrev Route := Frame.Route String

def successors (r : Route) := (r.yes,r.no)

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

private def booleanPeer (other : Input) (dst : Option String) (peer : Read String) :
    Read (Option (String × Core.IntDomain)) := do
  let hints := (operandHints (← read) (← get) [other]).toOperandContext
  let some name ← hints.booleanType? other.term peer (Option.join <$> dst.mapM typeOf) | return none
  let some t := (← read).source.environment.shapes.scalar? name | return none
  if t.intDomain?.isNone then return none
  let some domain := (Surface.Frame.scalarFit .boolean t false).promotion? | throw "incompatible Boolean peer"
  return some (name,domain)

def Input.atWidth (x : Input) (ty : String) : Read String := do
  if Surface.Frame.resultCall x.term || (x.term matches .literal ..) then return ← x.numberInput false (some ty)
  if x.term matches .name .. then
    let h := operandContext (← read) (← get)
    if h.shapes.isWord ty && (h.declared x.term).any h.shapes.isWord then return ← x.numberInput
  return ← x.readAs (some (← temporary ty))

def Input.number (x other : Input) (dst : Option String) (saved : Option String := none) : Read String := do
  let ctx ← read
  let resolve := fun t : Token => do return ctx.numericConstructor? {t with text := ← liftM (ctx.targetAt t)}
  if let some n ← ctx.source.environment.shapes.immediate? resolve nameType x.term other.term (saved.map typeOf) then
    return toString n
  if let some n ← Surface.Frame.wordPeer? resolve x.term other.term other.numberType then return toString n
  if (x.term matches .field ..) && !mayWrite other.term then
    let s ← get
    if let some t := ctx.calls.arrayField? ctx.source.environment.shapes s.types s.scope.names.place x.term then
      return ← name t.text
  let peer := do
    if let some ty := (← saved.mapM typeOf).join then return ty
    other.numberType
  if Surface.Frame.booleanSyntax x.term then
    return ← boolWord x.term.site (← x.readAs none ((← booleanPeer other dst peer).map Prod.fst))
  let h := (operandHints ctx (← get) [x,other]).toOperandContext
  if let some ty ← h.peerType? x.term other.term peer (Option.join <$> dst.mapM typeOf) then
    return ← x.atWidth ty
  if let some n := Surface.Frame.negatedInteger? x.term then
    if (← fixedDestination? dst).isSome ||
        (!Surface.Frame.integerAtom other.term && (← fixed (← peer))) then
      return "-" ++ toString n
    return ← if dst.isSome then x.wordInput else x.word
  let src ← x.numberInput false
  unless ← boolPlace src do return src
  let some (ty,domain) ← booleanPeer other dst peer | boolWord x.term.site src
  let out ← temporary ty
  integerInto x.term.site (some domain) out src
  return out

def inputValues (xs : List Input) (operand : Nat → Input → Read String := fun _ => Input.wordInput) : Read (List String) := do
  let ctx ← read
  let last := xs.length - 1 - xs.reverse.findIdx (fun x => ctx.editsInput x.term)
  let reads ← xs.mapIdxM fun i x => do hold x.term (← inputSlot (operand i x) (i < last))
  consumes reads
  return reads.map (·.saved)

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
  let enclosing := (← get).scope
  mark site a
  discard yes
  goto site join
  mark site b
  retainLenders enclosing []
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
  expr : Expr
  written : String
  cmp : Comparison
  lhs : String
  rhs : String

def Test.site (t : Test) := t.expr.site

def Test.boolean (input : Input) : Read Test :=
  return ⟨input.term, ">", ⟨.lt, true, false⟩, ← input.conditionInput, "0"⟩

abbrev Probe := (String × Bool) × Option Condition.Words

def Test.route (test : Test) (ctx : Route) : Read Probe := do
  let (yes, no) := successors ctx
  let (op, x, y) ← operands test.expr test.cmp test.lhs test.rhs
  let at_ ← checkpoint test.site
  let words ← observe test.written test.lhs test.rhs (.branch (some yes) (some no))
  let (first, second) := if test.cmp.reversed then (no, yes) else (yes, no)
  effect test.site op [x, y] (.branch first second)
  return ((at_,test.cmp.reversed),words)

abbrev SelectWord := Option String → String → String → Read String

private def emitChoice (s : Site) (out : String) (boolean : Bool) (n : String) :=
  if boolean then assignBool s (some out) (n != "0") else put s (some out) n

def Test.select (readTest : Read Test) : SelectWord := fun dst yes no => do
  let test ← readTest
  let out ← result dst
  let boolean ← boolPlace out
  let (op, x, y) ← operands test.expr test.cmp test.lhs test.rhs boolean
  let (pass, fail) := if test.cmp.reversed then (no, yes) else (yes, no)
  if op == "str-eq" then
    let eq : Decision := fun ctx =>
      let (yes, no) := successors ctx
      effect test.site op [x, y] (.branch yes no)
    let value := emitChoice test.site out boolean
    alternatives test.site eq (value pass) (value fail)
    return out
  let viaWord ← if boolean && pass == "0" && op == "eq" then wordOperands test.lhs test.rhs
    else pure (boolean && x.toNat?.isSome && y.toNat?.isSome)
  let target ← if viaWord then temporary else pure out
  predicate test.written test.lhs test.rhs (.select target yes no)
  if boolean && !viaWord then
    if pass == "0" && op != "eq" then
      effect test.site (if op == "lt" then "int.le" else "int.lt") [out,y,x]
    else
      effect test.site ("int." ++ op) [out,x,y]
      if pass == "0" then
        let one ← temporary "bool"
        effect test.site "bool-set" [one,"true"]
        effect test.site "bool-xor" [out,out,one]
    return out
  effect test.site ("select." ++ op) [target, x, y, pass, fail]
  if viaWord then effect test.site "int.eq" [out,target,"1"]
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

/-- Three observations of one source expression. The direct word arms of an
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
  scalarInput {term := e, eval := receive none, produce? := some receive}

private def predicateTerm (e : Expr) (inspect : Inspect) (selectWord : SelectWord) : Term :=
  let eval := fun (dst : Option String) => do
    let some out := dst | return ← selectWord none "1" "0"
    let scalar := (← typeOf out).bind (← read).source.environment.shapes.scalar?
    match scalar.bind Surface.Frame.PredicateForm.ofScalar? with
    | none => return ← selectWord dst "1" "0"
    | some .literals =>
      if scalar matches some .boolean then return ← selectWord dst "1" "0"
      alternatives e.site (inspectCondition e inspect) (assignBool e.site dst true) (assignBool e.site dst false)
    | some .bits => effect e.site "int.bits" [out,← selectWord none "1" "0"]
    return out
  {term := e, eval, inspect, selectWord}

private def planned (e : Expr) (inspect : Inspect) : Term :=
  predicateTerm e inspect fun dst yes no => do
    let out ← result dst
    let boolean ← boolPlace out
    let emit := emitChoice e.site out boolean
    alternatives e.site (inspectCondition e inspect) (emit yes) (emit no)
    return out

def decision (e : Expr) (branch : Decision) : Term :=
  planned e (inspectOperand e fun ctx => do branch ctx; return none)

def compareTerms (e : Expr) (token : Token) (cmp : Comparison) (operands : Read (String × String)) : Term :=
  let test : Read Test := do
    let (x, y) ← operands
    return ⟨e, token.text, cmp, x, y⟩
  predicateTerm e (inspectTest e test) (Test.select test)

def negation (e : Expr) (arg : Term) : Term :=
  predicateTerm e (fun ctx => arg.inspect ⟨ctx.no,ctx.yes⟩) fun dst yes no => arg.selectWord dst no yes

/-- Resolve the next operand's demand outside-in, then record the
    operands once each in source order. -/
def shortCircuit (e : Expr) (first : Term) (steps : List (Token × Term)) : Term :=
  planned e fun route => do
    let mut ctx := route
    let mut pending := []
    for (op,rhs) in steps do
      let next ← label
      pending := (op.toSite,next,rhs,ctx) :: pending
      ctx := if op.text == "&&" then ⟨next,ctx.no⟩ else ⟨ctx.yes,next⟩
    let mut rows := [← first.inspect ctx]
    for (site,next,rhs,outer) in pending do
      mark site next
      rows := (← rhs.inspect outer) :: rows
    return rows.reverse.flatten

private def wordArm? (out : String) (e : Expr) : Read (Option String) := do
  if let .literal _ n := e then return some (toString n)
  let ctx ← read
  let st ← get
  let owns := fun n => st.types[n]?.bind ctx.calls.storageType? matches some (.named ..)
  let some t := ctx.source.body.logical.choicePlace? st.scope.names.place owns st.newlyDeclared out e
    | return (Surface.Frame.wordConstant? e).map toString
  let key ← name t.text
  return if (← typeOf key).any ctx.source.environment.shapes.isWord then some key else none

def Input.readArm (input : Input) (out : String) : Read String :=
  stageOperands (input.readAs (some out)) (arm := true)

def conditional (site : Site) (test : Term) (yes no : Input) (out : String) : Read String := do
  let shapes := (← read).source.environment.shapes
  if (← typeOf out).any shapes.isWord then
    if let (some a, some b) := (← wordArm? out yes.term, ← wordArm? out no.term) then
      return ← test.selectWord (some out) a b
  alternatives site test.branch (yes.readArm out) (no.readArm out)
  return out

end Vive.Compiler.Correspondence.Framed
