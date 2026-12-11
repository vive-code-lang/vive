-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Problem

/-! Record lexical bindings, expression sites and task obligations during body checking. -/

namespace Vive.Surface.Elaboration

def track (s : Site) : Solve Unit := do
  if s.key.1 == 0 then modify fun q => {q with synthetic := q.synthetic.insert s.key s}

def note (s : Site) (v : Var) (target : Option CallTarget := none) : Solve Var := do
  track s
  modify fun q => {q with exprs := q.exprs.insert s.key (v,target)}
  return v

def stored (e : Expr) : Solve Unit := modify fun q => {q with stored := q.stored.insert e.site.key}

def lookup (t : Token) : Solve Local := do
  track t.toSite
  let some l := (← get).locals[t.text]? | atSite t.toSite "S_NAME" s!"unbound name {t.text}"
  if l.observation then
    atSite t.toSite "S_SCOPE" s!"observation '{t.text}' can only be consumed by its matching await"
  modify fun q => {q with origins := q.origins.insert t.toSite.key l.token, bindings := q.bindings.insert t.toSite.key l.var}
  return l

def bind (t : Token) (v : Var) (index := false) (parameter := false) : Solve Unit := do
  track t.toSite
  if (← get).scope.contains t.text then atSite t.toSite "S_DUPLICATE" "duplicate local binding"
  modify fun q =>
    {q with locals := q.locals.insert t.text ⟨t,v,index,parameter,false⟩, scope := q.scope.insert t.text,
            bindings := q.bindings.insert t.toSite.key v, origins := q.origins.insert t.toSite.key t}

def nested (action : Solve α) : Solve α := do
  let {scope,locals,..} ← get
  modify fun st => {st with scope := {}}
  let result ← action
  modify fun st => {st with scope, locals}
  return result

/-- Only a successful launch introduces a lexical obligation. Its payload
    has an ordinary inference variable, but the observation has no value ABI. -/
def bindObservation (t : Token) : Solve Var := do
  let v ← fresh
  if (← get).scope.contains t.text then atSite t.toSite "S_DUPLICATE" "duplicate observation"
  modify fun q =>
    {q with locals := q.locals.insert t.text {token := t, var := v, observation := true},
            scope := q.scope.insert t.text, pending := q.pending.insert t.text,
            origins := q.origins.insert t.toSite.key t}
  return v

def awaitObservation (t : Token) : Solve Var := do
  let q ← get
  let some l := q.locals[t.text]? | atSite t.toSite "S_SCOPE" s!"unknown observation '{t.text}'"
  unless l.observation && q.pending.contains t.text do
    atSite t.toSite "S_SCOPE" s!"'{t.text}' is not a live observation of this scope"
  if q.inside != q.taskDepth then
    atSite t.toSite "S_SCOPE" "a loop cannot consume an observation created outside it"
  modify fun st => {st with pending := st.pending.erase t.text, origins := st.origins.insert t.toSite.key l.token}
  return l.var

def settled (site : Site) : Solve Unit := do
  let pending := (← get).pending
  unless pending.isEmpty do
    atSite site "S_SCOPE" ("missing await for " ++ String.intercalate ", " pending.toList.mergeSort)

def samePending (site : Site) (before : Std.HashSet String) : Solve Unit := do
  let after := (← get).pending
  unless before.size == after.size && before.all after.contains do
    atSite site "S_SCOPE" "continuing paths must consume the same observations"

/-- Check each lexical arm with the entering obligations. Transfers check
    their target separately. Only continuing arms contribute to the join. -/
def branches (site : Site) (arms : Array α) (action : α → Solve Bool) : Solve Bool := do
  let before := (← get).pending
  let mut remaining := none
  for arm in arms do
    modify fun q => {q with pending := before}
    unless ← nested (action arm) do
      if let some prior := remaining then samePending site prior
      remaining := some (← get).pending
  modify fun q => {q with pending := remaining.getD {}}
  return remaining.isNone

def physical (e : Expr) (bound : Nat := UInt64.size-1) (overflow := "S_CONSTANT") : Solve Bool := do
  if let .literal s n := e then
    if n > bound then atSite s.toSite overflow s!"literal exceeds unsigned transport or position bound {bound}"
    discard <| note s.toSite (← fresh (some .rawWord))
    return true
  if let .unary op (.literal _ n) := e then
    if op.text == "-" && n != 0 then atSite op.toSite "S_UNSUPPORTED" "negative literal position or shift count"
  return false

end Vive.Surface.Elaboration
