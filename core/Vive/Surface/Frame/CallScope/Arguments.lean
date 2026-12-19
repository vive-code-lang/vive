-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex
import Vive.Core.Check.CallAccess
import Vive.Frontend.Layouts.Groups
import Vive.Source.Call
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Conditions
import Vive.Surface.Frame.Numeric
import Vive.Surface.Frame.Range
import Vive.Surface.Frame.Scalar

/-! Infer argument and result types from declared places and the call context. -/
namespace Vive.Surface.Frame

/-- An integer still written as an immediate in a physical frame has word width. -/
@[inline] def immediateType? (name : String) : Option String :=
  if name.front.isDigit then some "word" else none

def Callables.formalType? (s : Callables) (c : Callable) (ty : String) : Option Core.Ty :=
  if c.typeParams.contains ty then some (.var ty) else
  -- Written type arguments may carry rigid parameters of the enclosing declaration.
  Core.TypeExpr.builtinAtom ty <|> (s.typeScope.resolve (s.parameters ++ c.typeParams) (unanchored ty)).toOption

abbrev needsTypeArgument := TypeNames.mentions

/-- A parameter from the enclosing call can constrain a produced value
    only when its type is known in the caller's scope. -/
def Callable.inputHint (c : Callable) (f : Source.Formal) : Option String :=
  if c.typeParams.isEmpty then f.type
  else f.type.filter fun ty => !needsTypeArgument c.typeParams (unanchored ty)

def Callable.vacantHints {m : Type → Type} [Monad m] (c : Callable) (places : List (String × String))
    (typeOf : String → m (Option String)) : m (List (Option String)) :=
  c.successResults.mapM fun f => (places.lookup f.name).elim (pure none) typeOf

/-- A wider slot can receive every value of the input type.
    Edits, transfers and both exits keep their original places. -/
@[inline] def Callable.widenInput {m : Type → Type} [Monad m] (c : Callable) (shapes : RecordShapes)
    (hints : Std.HashMap String String) (f : Source.Formal) (x : String) (typeOf : String → m (Option String))
    (promote : String → String → Core.IntDomain → m String) : m String := do
  unless c.mode f == .read || c.mode f == .value do return x
  let some ty := c.inputHint f <|> hints[f.name]? | return x
  let .wider domain := shapes.integerFit (← typeOf x) (some ty) | return x
  promote x ty domain

/-- Core expands groups and capabilities. A frame of individual slots
    can reuse the same positions from binding through output inference. -/
structure CallLayout where
  callee : Callable
  slots? : Option (List Source.Formal)

/-- Storage stays in declaration order. Protocol selectors, including
    partial assertions on a joined arm, occupy no storage position. -/
def Callable.cutFrame (c : Callable) (cut : List String) :=
  if cut.isEmpty && !c.frame.entry.any (· matches .capability _) then c
  else {c with frame.entry := c.storageRoles ++ cut.map .capability}

def Callable.writtenFrame (c : Callable) (words : List String) :=
  c.cutFrame (words.filter (Source.hasMarker · '@'))

def Callable.layout (c : Callable) : CallLayout :=
  ⟨c, c.frame.entry.mapM fun | .slot f => some f | _ => none⟩

/-- A store supplies leading places. Grants do not occupy any of those positions. -/
def Callable.argumentFields (c : Callable) (leading : Nat) :=
  if leading == 0 then c.frame.entry else c.storageRoles.drop leading

def sameCut (s : Callables) : List Source.Field → List String → Bool
  | .group g :: fs, n :: ns => (FrameSyntax.storageKey g == n || (Source.hasMarker n '%' &&
      (s.frame? g).any fun left => (s.frame? n).any fun right => left.1.key == right.1.key)) && sameCut s fs ns
  | _ :: fs, n :: ns => !Source.hasMarker n '%' && sameCut s fs ns
  | [],[] => true
  | _,_ => false

/-- Project both exits along with storage. Captures and resident workers
    need the same masks for selection, success and refusal. -/
def Callable.atEntry (declared : Callable) (s : Callables) (entry : List Source.Field) : Callable :=
  let groups := Frontend.Layouts.frameKeys entry fun n => (s.frame? n).map (·.1.key)
  let kept := Analysis.NameIndex.first id groups
  let member (n : String) : List String := Id.run do
    unless Source.hasMarker n '%' do return [n]
    let some (f,state) := s.frame? n | return [n]
    if (kept.get f.key).isSome then return [n]
    let .ok active := f.select state | return [n]
    return Frontend.Layouts.resultGroup declared.modulePath ⟨f,active⟩
  let exit_ (e : Source.Exit) :=
    if e.fields.any (Source.hasMarker · '%') then {e with fields := e.fields.flatMap member} else e
  {declared with frame := {declared.frame with entry,ok := exit_ declared.frame.ok,err := exit_ declared.frame.err}}

/-- A resident editor always borrows the declaration’s grants. -/
def Callable.withDeclaredGrants (bound declared : Callable) (s : Callables) : Callable :=
  if s.frames.isEmpty then declared else
  {bound with frame.entry := bound.storageRoles ++ declared.frame.entry.filter (· matches .capability _)}

/-- Keep complete storage markers where the caller wrote them. Individual
    arguments take their types from the corresponding physical positions. -/
def CallLayout.atCut (layout : CallLayout) (s : Callables) (skip : Nat) (args : List String) : CallLayout := Id.run do
  if s.frames.isEmpty then return layout
  let c := layout.callee
  let fields := c.argumentFields skip
  if sameCut s fields args then return layout
  let some slots := fields.flatMapM (expand c.modulePath) | return layout
  let some row := collect slots args [] | return layout
  let entry := if skip == 0 then row else c.storageRoles.take skip ++ row
  let c := {c with columns? := if skip == 0 then some slots else none}
  return (c.atEntry s entry).layout
where
  expand (file : Option String) : Source.Field → Option (List Source.Field)
    | .group marker => do
      let (f,state) ← s.frame? marker
      return Frontend.Layouts.inputGroup file ⟨f,← (f.select state).toOption⟩
    | .capability _ => some []
    | field => some [field]
  collect (fields : List Source.Field) : List String → List Source.Field → Option (List Source.Field)
    | [],acc => if fields.isEmpty then some acc.reverse else none
    | n::ns,acc =>
      if Source.hasMarker n '%' then do
        let (f,state) ← s.frame? n
        let key := "%" ++ f.key ++ state.elim "" ("." ++ ·)
        collect (fields.drop f.fields.length) ns (.group key :: acc)
      else if Source.hasMarker n '@' then
        collect fields ns (.capability n :: acc)
      else match fields with
        | field::rest => collect rest ns (field :: acc)
        | [] => none

private def inputRoot (n : String) := n.takeWhile fun c => c != '.' && c != '['

/-- A physical slot can share a name with a lexical binding. Anchor
    it as for a named place so that a later lookup cannot retarget it. -/
@[inline] def fixedOperand (bindings : Std.HashMap String String) (n : String) :=
  let root := inputRoot n
  if bindings.contains root then
    ("#" ++ n,bindings.insert ("#" ++ root) root)
  else (n,bindings)

/-- Occupied slots have been evaluated. Only vacant positions still
    denote names in the lexical scope that can introduce a place. -/
def Callable.fixedInputs? (c : Callable) (bindings : Std.HashMap String String) (row : List String) :
    Option (List String × Std.HashMap String String) := do
  guard (!bindings.isEmpty && row.any (bindings.contains ∘ inputRoot))
  let mut fixed := bindings
  let mut actuals := #[]
  for field in c.frame.entry, n in row do
    match field with
    | .slot f =>
      let (key,next) := if f.live then fixedOperand fixed n else (n,fixed)
      fixed := next
      actuals := actuals.push key
    | _ => actuals := actuals.push n
  return (actuals.toList,fixed)

/-- A bound import retains private member names. An unbound marker
    supplies ordinary places with the same labels, in field order. -/
@[inline] def Callables.groupMembers (s : Callables) (file : Option String) (entry : List Source.Field)
    (group : FrameSyntax.Frame) (visit : String → α) : List α :=
  let bound := Frontend.Layouts.frameKeys entry fun k => (s.frame? k).map (·.1.key)
  let file := if bound.contains group.key then file else none
  Frontend.Layouts.withSlots file ⟨group,none⟩ fun name _ => group.fields.map fun f => visit (name f.name)

/-- A lexical closure captures each place in the mode of the corresponding
    input. A forwarded group can hide several captures behind one marker. -/
def Callable.captureArguments (c : Callable) (s : Callables) (file : Option String) (caller : Source.Signature)
    (outer : Std.HashSet String) (skip : Nat) (args : List String) : Except String (List (String × CallMode)) := do
  let fields := (c.argumentFields skip).flatMap fun f => (CallLayout.atCut.expand s c.modulePath f).getD [f]
  let names := (← Source.Call.resultArguments args).flatMap fun (n,dst) => Id.run do
    unless Source.hasMarker n '%' do return [(n,dst)]
    let some (g,_) := s.frame? n | return []
    let key := "%" ++ g.key
    if outer.contains key then return List.replicate g.fields.length (key,dst)
    return s.groupMembers file caller.entry g (·,dst)
  let mut uses := []
  for field in fields, (n,dst) in names do
    let .slot f := field | continue
    if let some d := dst then
      uses := (d,.edit) :: (n,.read) :: uses
    else
      let item := (n,c.captureMode f)
      if uses.head? != some item then uses := item :: uses
  return uses.reverse

/-- Keep groups in the cut. Only an individual slot at a known
    position can give a fresh destination its type. -/
@[inline] def CallLayout.individuals (c : CallLayout) (skip : Nat) (actuals : List α) :
    List Source.Formal × List α :=
  if let some slots := c.slots? then (slots.drop skip,actuals)
  else
    let fields := c.callee.argumentFields skip
    if fields.length != actuals.length then ([],[])
    else ((fields.zip actuals).filterMap fun
      | (.slot f,arg) => some (f,arg)
      | _ => none).unzip

/-- Worker grants replace individual slots. Keep storage markers in
    declaration order so each replacement keeps its position. -/
def CallLayout.markers (c : CallLayout) (row : List String) : List (Option String) :=
  if c.slots?.isSome then [] else
    c.callee.frame.entry.zipWith (fun field n => if field matches .slot _ then none else some n) row

def restoreMarkers : List (Option String) → List String → List String
  | some n :: rest, row => n :: restoreMarkers rest row
  | none :: rest, n :: row => n :: restoreMarkers rest row
  | _, row => row

/-- The anonymous return slot belongs only to the success exit. A named
    binding can receive the callee's partial result before refusal. -/
def refusalBinding? (dst : Option String) := dst.filter (· != anonymousResult)

def requiredPlace : Source.Field → Bool
  | .slot f => f.live
  | _ => false

namespace Callable

def frameOperands (c : Callable) (slot : Source.Formal → String) :=
  c.frame.entry.map (frameOperand slot)

/-- Read a delivered value in its own type before converting it. -/
inductive ResultConversion
  | integer (read : IntegerRead)
  | requiresCast (actual : String)

/-- A taken input or a result retained on refusal keeps its declared place. -/
def singleFreshResult (c : Callable) : Bool :=
  match c.successResults with
  | [f] => !f.live && !c.failureResults.any (·.name == f.name)
  | _ => false

/-- Use the types of the resolved places. A type parameter can have the
    same spelling as an alias in the caller. -/
@[inline] def resultConversion? {m : Type → Type} [Monad m] (c : Callable) (shapes : RecordShapes)
    (resolve : String → Option Core.Ty) (typeOf : String → m (Option String))
    (src : String) (dst hint : Option String) :
    m (Option (String × ResultConversion)) := do
  if dst == some src then return none
  let some target ← dst.elim (pure hint) typeOf | return none
  let some actual ← typeOf src | return none
  if actual == target || !c.singleFreshResult then return none
  unless shapes.isScalar target do return none
  let r := shapes.integerRead resolve (some actual) (some target)
  if r.implicit then return some (target, .integer r)
  -- A hint may come from an enclosing checked conversion.
  if dst.isSome && shapes.isInteger target && (r.fit matches .checked) && (r.referent?.isSome || shapes.isInteger actual || shapes.boolean actual) then
    return some (target, .requiresCast actual)
  return none

end Callable

/-- A computed operand can initialize a fresh place. Borrow, edit and move
    expressions identify existing storage and retain their explicit modes. -/
def computedInput : Expr → Bool
  | .literal .. | .boolean .. | .binary .. | .index .. | .call .. => true
  | .name t => t.isDecimal
  | .unary op _ => !["move","edit","&"].contains op.text
  | .field root _ => computedInput root
  | _ => false

def arithmeticInput : Expr → Bool
  | .binary .. | .unary {text := "~", ..} _ | .unary {text := "-", ..} _ => true
  | _ => false

/-- A prepared offer transfers a value even when the place it came
    from stays live. An inferred receiver gets its type from the value. -/
@[inline] def Callable.consumesValue (c : Callable) (f : Source.Formal) :=
  f.byValue && c.frame.logical.any (·.consumed.contains f.name)

private def contextualNumber (e : Expr) := contextualInteger e || (decimalAtom? e).isSome

def scalarInputSyntax (e : Expr) := booleanSyntax e || contextualNumber e

/-- Only a concrete formal supplies storage in the caller. An abstract
    parameter can have the same spelling as an unrelated local type.
    A sibling or result can still give a contextual expression its precision. -/
def Callable.inputType? (c : Callable) (s : Callables) (shapes : RecordShapes) (e : Expr) (f : Source.Formal)
    (hint : Option String) : Option String := do
  let declared := if f.type.isNone && !c.consumesValue f then some "word" else c.inputHint f
  let target ← hint <|> if booleanSyntax e then some "bool" else declared
  if declared.isSome && target != "word" && scalarInputSyntax e then
    return shapes.numberType s.storageType? target
  if some target == declared then return target
  let some carrier := shapes.scalar? target | declared
  if !shapes.integerCarrier carrier then some target
  else if target != "word" &&
      (arithmeticInput e || (e matches .call {text := "if word", ..} _) || booleanSyntax e || contextualInteger e) then some target
  else declared

def Callable.needsContext (c : Callable) (f : Source.Formal) : Expr → Bool
  | .call .. | .unary {text := "..", ..} (.literal _ 0) => true
  | e => arithmeticInput e || contextualNumber e || (computedInput e && c.mode f == .take)

namespace Callables

/-- A loan parameter gives the type of the storage to allocate and lend. -/
def allocationResult? (s : Callables) (t : Token) (expected : Option String) : Option String := do
  guard t.isIntrinsic
  let ty ← allocationType? t.text
  if ty != "buffer" && ty != "slots" then return ty
  return ((expected.bind s.storageType?).map (·.referent.spelling)).getD ty

private def bindInput (widen : Bool) (bindings : Core.TypeBindings.Env) (f a : Core.Ty) : Core.TypeBindings.Env :=
  let a := if (f matches .ref _) && !(a matches .ref _) then .ref a else a
  Core.TypeBindings.gather (m := Id) (fun bs p ty =>
    -- The lexical query can preserve an open field in a compound
    -- argument. A slot needs a complete type from another input or result.
    if ty == .var openArgument || ty.anyTerm (· == .named openArgument []) then bs else
    let replace := fun old : Core.Ty =>
      widen && ty.isScalar && (!old.isScalar || (scalarFit old ty false).promotion?.isSome)
    if (bs.lookup p).all replace then (p,ty) :: bs else bs)
    bindings f a

/-- Match the supplied arguments in declaration order. A caller
    selecting a shared width considers every scalar occurrence,
    including fields and loans. Defaults fill remaining parameters. -/
def inputBindings (s : Callables) (c : Callable) (evidence defaults : TypeEvidence)
    (widen := false) (lexical := false) : Except String Core.TypeBindings.Env := do
  let scope : Core.TypeScope ← s.aliasScope.elim (pure {}) (·.get)
  let params := if lexical then openArgument :: s.parameters else s.parameters
  let typeOf := c.frame.withTypes id
  let gather := fun (inputs : TypeEvidence) (select : Bool) (initial : Core.TypeBindings.Env) => Id.run do
    let mut bindings := initial
    for (formal,actual) in inputs do
      let some declared := typeOf formal | continue
      let .ok f := if c.typeParams.contains declared then .ok (.var declared)
        else scope.resolve c.typeParams (unanchored declared) | continue
      let .ok a := scope.resolve params (unanchored actual) | continue
      bindings := bindInput select bindings f a
      if !select && c.typeParams.all (fun n => (bindings.lookup n).isSome) then return bindings
    return bindings
  return gather defaults false (gather evidence widen [])

/-- The argument list retains declaration order. A receiver can
    select an interface implementation and its associated types. -/
def inferArguments (s : Callables) (c : Callable) (evidence defaults : TypeEvidence)
    (widen := false) (lexical := false) : Except String (Callable × List (String × String)) := do
  let bindings ← s.inputBindings c evidence defaults widen lexical
  if c.frame.member.isSome then
    if let some receiver := bindings.lookup "Self" then
      if let some types := c.associatedTypes? s.associated s.captured receiver then
        return (← c.specialize types,[])
  let typeParams := c.typeParams.filter fun n => (bindings.lookup n).isNone
  let args := c.typeParams.filterMap fun n => (bindings.lookup n).map fun t => (n,s.spelling t)
  return ({c with typeParams},args)

def inferStorage (s : Callables) (c : Callable) (evidence : TypeEvidence)
    (defaults : TypeEvidence := #[]) (allTypes := false) (widen := false) : Except String Callable := do
  if c.typeParams.isEmpty then return c
  let (proc,args) ← s.inferArguments c evidence defaults widen
  if args.isEmpty then return proc
  let resolved := proc.mapTypes (TypeNames.substitute args)
  let inferred := if allTypes && proc.typeParams.isEmpty then args.map Prod.snd else []
  return {resolved with inferred}

def inferExpression (s : Callables) (c : Callable) (evidence : TypeEvidence)
    (expected : Option String) (defaults : TypeEvidence := #[]) : Except String Callable := do
  -- A nested call has no destination yet. Supply the consuming parameter's
  -- type as the last piece of evidence without creating a temporary.
  let mut evidence := evidence
  if let some ty := expected then
    if let [f] := c.successResults then evidence := evidence.push (f,ty)
  let resolved ← s.inferStorage c evidence defaults
  unless resolved.typeParams.isEmpty do
    for f in resolved.frame.formals do
      let ty := (f.type <|> resolved.frame.resultType f.name).getD "word"
      if !f.live && needsTypeArgument resolved.typeParams (unanchored ty) then
        let role := if f.name == anonymousResult then "the result type" else s!"the type of '{f.name}'"
        throw s!"cannot infer {role}. Use a typed destination or supply type arguments"
  return resolved

/-- Only equal storage can receive a result without conversion. Compare
    anchored types by their full spelling to retain the borrow origin. -/
def inlineResult (s : Callables) (ty dst : String) : Bool :=
  ty == dst || (!ty.contains '@' && !dst.contains '@' &&
    (s.storageType? ty).any fun t => s.storageType? dst == some t)

/-- No earlier binding can fill the anonymous return slot. For a tuple,
    index vacancies introduced before or after argument evaluation.
    Repeated destinations need ordered publication. -/
def freshResults (targets before after : List String) : Analysis.NameIndex Bool :=
  if targets matches [] | [_] then
    ⟨fun n => n == anonymousResult || before.contains n || after.contains n⟩
  else if Vive.allDistinct targets then ⟨(Std.HashSet.ofList (before ++ after)).contains⟩
  else ⟨fun _ => false⟩

structure ResultPlace where
  ty : String
  direct : Bool

/-- A loan needs its own slot when the caller receives the scalar it
    refers to. A reference destination receives the grant directly. -/
def ResultPlace.directTo (p : ResultPlace) (c : Callable) (shapes : RecordShapes) (dst : Option String) :=
  p.direct && !(dst.any (fun ty => ty != p.ty && shapes.isScalar ty) && c.singleFreshResult)

/-- A loan is installed directly by a call edge. Its local has no formal
    origin. A scoped product instead keeps its anchors in the caller's names. -/
def resultPlace (s : Callables) (ty : String) (actual : String → String := id) : ResultPlace :=
  if !ty.contains '@' then ⟨ty, (s.storageType? ty).any Core.Ty.isLoanResult⟩
  else if (s.storageType? ty).any Core.Ty.isLoan then ⟨unanchored ty, true⟩
  else ⟨reanchor ty actual, false⟩

end Callables

end Vive.Surface.Frame
