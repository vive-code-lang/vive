-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.OperandHints
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.State
import Vive.Surface.Syntax.Equality

namespace Vive.Surface.Frame

variable {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]

/-- The first yield fixes each inferred slot. A later value can
    require a scalar read on edges that previously yielded a loan. -/
def OperandContext.yieldPlace (h : OperandContext m) (block : Option BlockValue)
    (dst : String) (ty : String) (e : Expr) (fresh : String → m String)
    (label : m String) (save : BlockValue → m Unit) : m String := do
  let some (.slots names places join keep (some reads)) := block | return dst
  if h.shapes.isScalar ty then return dst
  if let some scalar := h.shapes.scalarLoan? ty then
    if ← h.lendsResult e false then return dst
    let value ← fresh scalar
    save (.slots names places join keep (some (⟨dst,value,← label⟩ :: reads)))
    return value
  if let some t := h.calls.storageType? ty then
    if t.referent matches .named .. | .array .. then
      if some (t matches .ref _) != (← h.sharedChoice? e) then
        liftM (Except.error mixedAggregateChoice : Except String Unit)
  return dst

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
  let mut widths := none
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
    let declared := if c.typeParams.isEmpty then f.type.filter calls.reborrows else none
    if let .unary {text := "&", ..} src := arg then
      unless (fieldPath src).1 matches .name .. | .index .. do continue
      let kind ← declared.elim (h.ordinary arg) pure
      grants := (.input arg.site f.name,kind) :: grants
      continue
    let kind := unanchored (← h.ordinary arg)
    let produced := arg matches .call ..
    let slice := slices.slice result && f.type.any slices.slice
    if slice && !produced && (repeated || (arg matches .window ..) || !slices.slice kind) then
      let ty := if c.typeParams.isEmpty then f.type.getD kind else if slices.slice kind then kind
        else ((calls.window? kind false).map Prod.snd).getD result
      if arg matches .window .. then grants ← loanInputs h resolve arg ty grants
      grants := (.view arg.site f.name,ty) :: grants
    else if slice || calls.reborrows kind then
      if repeated then
        grants := (.view arg.site f.name,kind) :: grants
        continue
      -- A physical frame needs its own slot even for a named loan.
      unless produced || (c.mode f == .frame && calls.reborrows kind) do continue
      if produced then grants ← loanInputs h resolve arg kind grants
      grants := (.input arg.site f.name,kind) :: grants
    else if f.type.any calls.reborrows then
      if produced && !calls.canForget h.shapes kind then
        grants := (.input arg.site f.name,kind) :: grants
      let mut refType := declared.getD ("ref<" ++ kind ++ ">")
      -- A sole scalar lender of the result's type already fits.
      if declared.isNone && c.needsContext f arg && h.shapes.isScalar kind &&
          !((parents matches [_]) && calls.inlineResult refType result) then
        if widths.isNone then widths := some (← h.nestedHints c actuals [some result])
        if let some ty := c.inputHint f <|> widths.bind (fun xs => xs[f.name]?) then
          let expected := if calls.reborrows ty then ty else "ref<" ++ ty ++ ">"
          unless calls.inlineResult refType expected do refType := expected
      grants := (.view arg.site f.name,refType) :: grants
  return grants

/-- Pair loans by storage type. Owned inputs must also match in
    acquisition order because both arms share one cleanup sequence. -/
private def slotOrder (calls : Callables) (types kinds : List String) : Option (List Nat) := do
  let mut free := types.zipIdx
  let mut order := []
  for kind in kinds do
    let fits : String × Nat → Bool := fun (ty,_) => calls.inlineResult kind ty
    let pair ← if calls.reborrows kind then free.find? fits
      else (free.find? fun (ty,_) => !calls.reborrows ty).filter fits
    free := free.erase pair
    order := pair.2 :: order
  return order.reverse

def Callables.selectsLender (s : Callables) (ty : String) : Bool :=
  s.reborrows ty || (ty != "word" && (s.storageType? ty).any fun t => (t matches .slice _) || t.readsOctets)

/-- Reserve shared slots for loans that can back the selected result.
    A shorter arm lends through remaining slots of the result type. -/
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
  let some orders := if aligned then some [] else rows.mapM (slotOrder calls types) | return none
  let slots ← if let some p := prior then
      types.zipIdx.mapM fun (kind,i) => (p.slots.lookup (.parent e.site i)).elim (fresh kind) pure
    else types.mapM fresh
  let arms := arms.zip rows
  let plan := fun (places : List String) ((site,xs),kinds) =>
    let inputs := (xs.map Prod.fst).zip places
    let rest := places.drop xs.length
    let path := if same && rest.isEmpty then none else
      -- Equal storage can carry different type arguments. Keep each
      -- specialization in the lexical scope of its own call.
      let aliases := if same then [] else places.zip (kinds.map (TypeNames.storageName calls.parameters))
      some (site,LoanArm.mk (rest.headD out) (rest.zip (rest.drop 1 ++ [out])) aliases)
    (inputs,path)
  let plans := if orders.isEmpty then arms.map (plan slots) else
    let available := slots.toArray
    orders.zipWith (fun order arm => plan (order.map fun i => available[i]!) arm) arms
  return some ⟨out,plans.flatMap Prod.fst,plans.filterMap Prod.snd,nested⟩

end Vive.Surface.Frame
