-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.OperandHints
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.State
import Vive.Surface.Syntax.Equality

namespace Vive.Surface.Frame

variable {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]

/-- A later value can require scalar reads from earlier yields.
    A mixed expression has no single role. -/
def OperandContext.yieldPlace (h : OperandContext m) (block : Option BlockValue)
    (dst ty : String) (role : m (Option Bool)) (fresh : String → m String)
    (save : BlockValue → m Unit) : m String := do
  let some (.slots names places join keep (some reads)) := block | return dst
  if h.shapes.isScalar ty then return dst
  if let some scalar := h.shapes.scalarLoan? ty then
    if (← role) == some true then return dst
    let value ← fresh scalar
    save (.slots names places join keep (some {reads with values := (dst,value) :: reads.values}))
    return value
  if let some t := h.calls.storageType? ty then
    if t.referent matches .named .. | .array .. then
      if some (t matches .ref _) != (← role) then
        liftM (Except.error mixedAggregateChoice : Except String Unit)
  return dst

structure YieldRole where
  loan : Bool
  onRefusal : Bool := false

def Callables.yieldRoles (calls : Callables) (c : Callable) : List YieldRole :=
  let refused := Std.HashSet.ofList (c.failureResults.map (·.name))
  c.successResults.map fun f =>
    ⟨f.type.bind (calls.formalType? c) matches some (.ref _), refused.contains f.name⟩

/-- A forwarded call or await supplies all positions at once.
    Bind the loans, then copy those that supply scalar values. -/
def OperandContext.yieldRow? (h : OperandContext m) (block : m (Option BlockValue)) (roles : List YieldRole)
    (typeOf : String → m (Option String)) (fresh : String → m String) (save : BlockValue → m Unit)
    (invoke : Array (Option String) → m (Array String)) (copy publish : String → String → m Unit) :
    m (Option (Array String)) := do
  let some (.slots _ places _ _ inferred) ← block | return none
  let mut targets := places
  let mut snapshots := #[]
  for i in [:places.size], role in roles do
    let some dst := places[i]! | continue
    if inferred.isNone && role.onRefusal then continue
    let ty := (← typeOf dst).getD "word"
    if role.loan && h.shapes.isScalar ty then
      targets := targets.set! i (some (← fresh ("ref<" ++ ty ++ ">")))
      snapshots := snapshots.push (i,dst,ty)
    else
      let slot ← h.yieldPlace (← block) dst ty (pure (some role.loan)) fresh save
      targets := targets.set! i (some slot)
  -- A destination can back another result. Delay assignments made
  -- only on success until every required scalar read has finished.
  let stage := inferred.isNone && !snapshots.isEmpty
  if stage then
    for i in [:places.size], role in roles do
      let some dst := places[i]! | continue
      -- Preserve the places that also receive results on refusal.
      if role.onRefusal || targets[i]! != some dst then continue
      let ty := (← typeOf dst).getD "word"
      unless (h.calls.resultPlace ty).direct do
        targets := targets.set! i (some (← fresh ty))
  let mut result ← invoke targets
  for (i,dst,ty) in snapshots do
    let value ← if stage then fresh ty else pure dst
    copy value result[i]!
    result := result.set! i value
  if stage then
    for i in [:places.size] do
      let some dst := places[i]! | continue
      publish dst result[i]!
      result := result.set! i dst
  return some result

private def choiceArms : Expr → List Expr → List Expr
  | .call {text := "if word", ..} ⟨[_,a,b]⟩, rest => choiceArms a (choiceArms b rest)
  | e, rest => e :: rest

private def longer (a b : LenderRow) := if a.length < b.length then b else a

/-- Follow the base of a projected loan, independently of its coordinates. -/
private def projectedCall? : Expr → Option Expr
  | .field src .. | .index src .. | .window src .. | .unary {text := "&", ..} src =>
    if src matches .call .. then some src else projectedCall? src
  | _ => none

/-- Collect the fresh owners on which the borrowed result depends. -/
private partial def loanInputs (h : OperandHints m Expr)
    (resolve : Expr → m (Option (Callable × List Expr)))
    (term : Expr) (result : String) (acc : LenderRow) :
    StateT (List ((Expr × String) × LenderRow)) m LenderRow := do
  if term matches .call {text := "if word", ..} ⟨[_,_,_]⟩ then
    let row ← (choiceArms term []).foldlM (fun best arm => do
      let xs ← loanInputs h resolve arm result []
      modify (((arm,result),xs) :: ·)
      return longer best xs) []
    return row.reverse.zipIdx.foldl (fun xs ((_,kind),i) => (.parent term.site i,kind) :: xs) acc
  let slices : Callables.InputViews := {calls := h.calls}
  if let some src := projectedCall? term then
    return ← loanInputs h resolve src (unanchored (← h.ordinary src)) acc
  let some (c,actuals) ← resolve term | return acc
  let calls := h.calls
  let parents := calls.resultLenders c
  let mut grants := acc
  let mut hints := none
  for f in c.inputs, arg in actuals do
    unless parents.contains f.name && ((arg matches .call ..) || (projectedCall? arg).isSome) do continue
    -- A reference relay can copy a field or element. When its result
    -- supplies a slice, resolve the projection before that conversion.
    let forwards := (c.inputs matches [_]) && f.type == (c.successResults.head?.bind (·.type)).map unanchored &&
      (!(arg matches .field .. | .index ..) || calls.reborrows result || !f.type.any calls.reborrows)
    if !forwards && hints.isNone && !c.typeParams.isEmpty then hints := some (← h.nestedHints c actuals [some result])
    let fixed := f.type.filter fun ty => !needsTypeArgument c.typeParams ty
    let target := if forwards then some result else hints.bind (fun widths => widths[f.name]?) <|> fixed
    let infer : m String := do
      let some hint := target | return unanchored (← h.ordinary arg)
      let some ty := calls.storageType? hint | return unanchored (← h.ordinary arg)
      if (TypeNet.windowElement? ty).isSome then
        let (source,_) ← h.toOperandContext.inputReceiver c arg f (some hint)
        return unanchored (source.getD hint)
      let loan ← h.toOperandContext.lendsResult arg false
      if loan != (ty matches .ref _) then
        return calls.spelling (if loan then .ref ty else ty.referent)
      return unanchored hint
    let kind ← infer
    if calls.reborrows kind || slices.slice kind then
      grants ← loanInputs h resolve arg kind grants
    else if !calls.canForget h.shapes kind then
      grants := (.input arg.site f.name,kind) :: grants
  return grants

/-- Match the actual acquisitions of the first yield to the inputs
    that can lend to its result, including either arm of a nested choice. -/
def OperandHints.lendingSteps (h : OperandHints m Expr)
    (resolve : Expr → m (Option (Callable × List Expr))) (e : Expr) (ty : String)
    (since : Nat) (steps : List Close) : m (List Close) := do
  let (owners,nested) ← (loanInputs h resolve e (unanchored ty) []).run []
  let inputs := owners ++ nested.flatMap Prod.snd
  return (steps.takeWhile (·.id > since)).filter fun step => inputs.any fun (key,_) =>
    match key with
    | .input site _ | .parent site _ => site == step.site

def Callables.selectsLender (s : Callables) (ty : String) : Bool :=
  s.reborrows ty || (ty != "word" && (s.storageType? ty).any fun t => (t matches .slice _) || t.readsOctets)

/-- Match backing owners in acquisition order across the arms. -/
def OperandHints.choiceLenders? (h : OperandHints m Expr) (prior : Option ChoiceLenders)
    (e : Expr) (out ty : String) (resolve : Expr → m (Option (Callable × List Expr)))
    (fresh : String → m String) (homes : OwnerSlots := []) :
    m (Option ChoiceLenders) := do
  if prior.any (·.result == out) then return prior
  let slice := !ty.contains '@' && ({calls := h.calls} : Callables.InputViews).slice ty
  unless h.calls.reborrows ty || slice do return some ⟨out,[],[],[]⟩
  let ty := unanchored ty
  -- The enclosing call inspected nested arms at this result type to reserve parent slots.
  let known := prior.elim [] (·.nested)
  let inspect := (choiceArms e []).mapM fun arm => do
    let xs ← (known.lookup (arm,ty)).elim (loanInputs h resolve arm ty []) pure
    return (arm.site,xs.reverse)
  let (arms,nested) ← inspect.run known
  let row := arms.foldl (fun best (_,xs) => longer best xs) []
  if row.isEmpty then return if slice then some ⟨out,[],[],nested⟩ else none
  let calls := h.calls
  let types := if homes.isEmpty then row.map Prod.snd else homes.map Prod.fst
  let rows := arms.map fun (_,xs) => xs.map Prod.snd
  let same := rows.all (· == types)
  let aligned := same || rows.all (fun xs => xs.length == types.length && (xs.zip types).all fun (a,b) => calls.inlineResult a b)
  unless aligned do
    if homes.isEmpty then liftM (Except.error unevenOwners : Except String Unit)
    return none
  let slots ← if !homes.isEmpty then pure (homes.map Prod.snd) else if let some p := prior then
      types.zipIdx.mapM fun (kind,i) => (p.slots.lookup (.parent e.site i)).elim (fresh kind) pure
    else types.mapM fresh
  let inputs := arms.flatMap fun (_,xs) => (xs.map Prod.fst).zip slots
  let aliases := if same then [] else (arms.zip rows).map fun ((site,_),kinds) =>
    (site,slots.zip (kinds.map (TypeNames.storageName calls.parameters)))
  return some ⟨out,inputs,aliases,nested⟩

end Vive.Surface.Frame
