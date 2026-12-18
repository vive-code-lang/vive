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

/-- A nested result retains its lenders. Visit those inputs before
    reserving the slot for the result itself. -/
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
  if let .window src .. := term then
    unless src matches .call .. | .window .. do return acc
    let kind := unanchored (← h.ordinary src)
    unless slices.slice kind do return acc
    return (.held src,kind) :: (← loanInputs h resolve src kind acc)
  let some (c,actuals) ← resolve term | return acc
  let calls := h.calls
  let parents := calls.resultLenders c
  let mut grants := acc
  let mut names : List String := []
  for f in c.inputs, arg in actuals do
    let mut repeated := false
    if let .name t := arg then
      if c.mode f == .read then
        repeated := names.contains t.text
        names := t.text :: names
    unless parents.contains f.name do continue
    let slice := f.type.any slices.slice
    let produced := arg matches .call ..
    unless slice || produced do continue
    let kind := unanchored (← h.ordinary arg)
    if slice && !produced && (repeated || (arg matches .window ..) || !slices.slice kind) then
      let ty := if c.typeParams.isEmpty then f.type.getD kind else if slices.slice kind then kind
        else ((calls.window? kind false).map Prod.snd).getD result
      if arg matches .window .. then grants ← loanInputs h resolve arg ty grants
      grants := (.view arg.site f.name,ty) :: grants
    else if produced || c.mode f == .frame then
      -- Shared descriptors can retire at a join. Every arm must give
      -- a surviving owner the same storage and cleanup obligation.
      let ref := calls.reborrows kind
      if produced && (slice || ref) then
        grants ← loanInputs h resolve arg kind grants
      if slice || (!ref && f.type.any calls.reborrows && !calls.canForget h.shapes kind) then
        grants := (.input arg.site f.name,kind) :: grants
  return grants

def Callables.selectsLender (s : Callables) (ty : String) : Bool :=
  s.reborrows ty || (ty != "word" && (s.storageType? ty).any fun t => (t matches .slice _) || t.readsOctets)

/-- Match backing owners in acquisition order. A shorter window path
    can lend through remaining slots of the result type. -/
def OperandHints.choiceLenders? (h : OperandHints m Expr) (prior : Option ChoiceLenders)
    (e : Expr) (out ty : String) (resolve : Expr → m (Option (Callable × List Expr)))
    (fresh : String → m String) :
    m (Option ChoiceLenders) := do
  if prior.any (·.result == out) then return prior
  -- A named slice keeps its incoming lenders. Other slices need
  -- shared parent slots for the cuts and calls that supply them.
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
  let types := row.map Prod.snd
  let rows := arms.map fun (_,xs) => xs.map Prod.snd ++ List.replicate (types.length - xs.length) ty
  let same := rows.all (· == types)
  let aligned := same || rows.all (fun xs => (xs.zip types).all fun (a,b) => calls.inlineResult a b)
  unless aligned do return none
  let slots ← if let some p := prior then
      types.zipIdx.mapM fun (kind,i) => (p.slots.lookup (.parent e.site i)).elim (fresh kind) pure
    else types.mapM fresh
  let plans := (arms.zip rows).map fun ((site,xs),kinds) =>
    let inputs := (xs.map Prod.fst).zip slots
    let rest := slots.drop xs.length
    let path := if same && rest.isEmpty then none else
      -- Equal storage can carry different type arguments. Keep each
      -- specialization in the lexical scope of its own call.
      let aliases := if same then [] else slots.zip (kinds.map (TypeNames.storageName calls.parameters))
      some (site,LoanArm.mk (rest.headD out) (rest.zip (rest.drop 1 ++ [out])) aliases)
    (inputs,path)
  return some ⟨out,plans.flatMap Prod.fst,plans.filterMap Prod.snd,nested⟩

end Vive.Surface.Frame
