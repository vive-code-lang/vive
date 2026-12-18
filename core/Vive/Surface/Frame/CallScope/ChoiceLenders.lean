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

/-- Follow the base of a projected loan, independently of its coordinates. -/
private def projectedCall? : Expr → Option Expr
  | .field src .. | .index src .. | .window src .. | .unary {text := "&", ..} src =>
    if src matches .call .. then some src else projectedCall? src
  | _ => none

private abbrev OwnerUses := List (List (OwnerInput × String))

/-- Collect the fresh owners on which the borrowed result depends. -/
private partial def loanInputs (h : OperandHints m Expr)
    (resolve : Expr → m (Option (Callable × List Expr)))
    (term : Expr) (result : String) (acc : OwnerUses) :
    StateT (List Site) m OwnerUses := do
  if let .call {text := "if word", ..} ⟨[_,a,b]⟩ := term then
    let left ← loanInputs h resolve a result []
    let right ← loanInputs h resolve b result []
    unless left.length == right.length do liftM (Except.error unevenOwners : Except String Unit)
    modify (term.site :: ·)
    return left.zipWith (· ++ ·) right ++ acc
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
      grants := [((arg.site,f.name),kind)] :: grants
  return grants

/-- Match the actual acquisitions of the first yield to the inputs
    that can lend to its result, including either arm of a nested choice. -/
def OperandHints.lendingSteps (h : OperandHints m Expr)
    (resolve : Expr → m (Option (Callable × List Expr))) (e : Expr) (ty : String)
    (since : Nat) (steps : List Close) : m (List Close) := do
  let (owners,_) ← (loanInputs h resolve e (unanchored ty) []).run []
  return (steps.takeWhile (·.id > since)).filter fun step =>
    owners.any fun uses => uses.any (·.1.1 == step.site)

def Callables.selectsLender (s : Callables) (ty : String) : Bool :=
  s.reborrows ty || (ty != "word" && (s.storageType? ty).any fun t => (t matches .slice _) || t.readsOctets)

/-- Match backing owners in acquisition order across the arms. -/
def OperandHints.choiceLenders? (h : OperandHints m Expr) (prior : Option ChoiceLenders)
    (e : Expr) (out ty : String) (resolve : Expr → m (Option (Callable × List Expr)))
    (fresh : String → m String) (homes : OwnerSlots := []) :
    m (Option ChoiceLenders) := do
  if prior.any (·.result == out) then return prior
  let slice := !ty.contains '@' && ({calls := h.calls} : Callables.InputViews).slice ty
  unless h.calls.reborrows ty || slice do return some ⟨out,[],[]⟩
  let ty := unanchored ty
  if let some p := prior then
    if p.nested.contains e.site then return some {p with result := out}
  let (owners,nested) ← (loanInputs h resolve e ty []).run []
  if owners.isEmpty then return if slice then some ⟨out,[],nested⟩ else none
  if !homes.isEmpty && homes.length != owners.length then return none
  let mut inputs := []
  let mut ps := homes
  for uses in owners.reverse do
    let kind := ps.head?.map Prod.fst |>.getD uses.head!.2
    let same := uses.all (·.2 == kind)
    unless same || uses.all (fun (_,t) => h.calls.inlineResult t kind) do
      if homes.isEmpty then liftM (Except.error unevenOwners : Except String Unit)
      return none
    let slot ← ps.head?.elim (fresh kind) (fun p => pure p.2)
    ps := ps.drop 1
    for (k,t) in uses do
      let alias? := if same then none else some (TypeNames.storageName h.calls.parameters t)
      inputs := (k,OwnerGrant.mk slot alias?) :: inputs
  return some ⟨out,inputs,nested⟩

end Vive.Surface.Frame
