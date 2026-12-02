-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Numeric

namespace Vive.Surface.Elaboration

abbrev Var := Nat

structure Variable where
  parent : Var
  rank : Nat := 0
  type : Option Ty := none
  deriving Inhabited

structure Local where
  token : Token
  var : Var
  countIndex : Bool := false
  parameter : Bool := false
  observation : Bool := false
  deriving Inhabited

structure Signature where
  params : Array (Token × Var × ParamMode)
  /-- One monomorphic identity shared by the body and all callers. -/
  result : Var
  deriving Inhabited

/-- A validated private numeric header. Its binder never enters ground Ty or
    ordinary monomorphic signatures; each call requests its own closed instance. -/
structure NumericTemplate where
  path : String := ""
  decl : Decl := default
  binder : Token := default
  arity : Nat := 0
  /-- None names this call's binder; some is an already validated closed scalar. -/
  parameterTypes : Array (Option Ty) := #[]
  /-- None shares the numeric binder; some is the validated fixed Bool result.
      Lexical binder identity takes precedence over the spelling Bool. -/
  resultType : Option Ty := none
  deriving Inhabited

/-- Retarget only after this occurrence's numeric cell is known. Site alone is
    not identity: separate checked functions/clones can share authored sites. -/
structure TemplateCall where
  template : Token := default
  functionName : String := ""
  path : String := ""
  site : Site := default
  «variable» : Var := 0
  deriving Inhabited

inductive Constraint where
  | numeric (s : Site) (v : Var)
  | scalar (s : Site) (v : Var)
  | wrapping (s : Site) (v : Var)
  | signed (s : Site) (v : Var)
  | assignable (s : Site) (v : Var)
  | bindable (s : Site) (v : Var)
  | count (s : Site) (v : Var)
  deriving Inhabited

structure Problem where
  env : TypeEnv
  /-- Only set during isolated package scheme admission. No abstract value
      enters an instance, ABI, or lowering. -/
  binder? : Option Ty := none
  needs : NumericRequirements := {}
  externalNames : Std.HashSet String := {}
  path : String := ""
  heads : StatementHeads := {}
  parents : Array Variable := #[]
  concrete : Std.HashMap Ty Var := {}
  signatures : Std.HashMap String Signature := {}
  templates : Std.HashMap String NumericTemplate := {}
  templateCalls : Array TemplateCall := #[]
  functionName : String := ""
  tags : Std.HashSet String := {}
  constraints : Array (String × Constraint) := #[]
  defaults : Array (String × Site × Var × Ty) := #[]
  locals : Std.HashMap String Local := {}
  scope : Std.HashSet String := {}
  exprs : SiteMap (Var × Option CallTarget) := {}
  bindings : SiteMap Var := {}
  origins : SiteMap Token := {}
  synthetic : SiteMap Site := {}
  stored : Std.HashSet (Nat × Nat) := {}
  calls : Std.HashSet String := {}
  result : Ty := .named "Bool"
  inside : Nat := 0
  task : Bool := false
  taskDepth : Nat := 0
  pending : Std.HashSet String := {}
  deriving Inhabited

def Problem.numeric (q : Problem) (ty : Ty) :=
  (q.env.domain ty).isSome || q.binder? == some ty

abbrev Solve := Pass Problem

def atSite (s : Site) (code msg : String) : Solve α := do
  liftM <| failAt (← get).path s code msg

/-- Ground types never change. All occurrences of the same ground type can share one
    solver cell; lexical identities and constants remain attached to individual sites. -/
def fresh (type : Option Ty := none) : Solve Var := do
  if let some t := type then
    if let some v := (← get).concrete[t]? then return v
    let i := (← get).parents.size
    modify fun q => {q with parents := q.parents.push ⟨i,0,type⟩,concrete := q.concrete.insert t i}
    return i
  let i := (← get).parents.size
  modify fun q => {q with parents := q.parents.push ⟨i,0,none⟩}
  return i

partial def root (v : Var) : Solve Var := do
  let cell := (← get).parents[v]!
  if cell.parent == v then return v
  let r ← root cell.parent
  if r != cell.parent then modify fun q => {q with parents := q.parents.modify v ({· with parent := r})}
  return r

def typeOf (v : Var) : Solve (Option Ty) := do
  let i ← root v
  return (← get).parents[i]!.type

def combine (s : Site) (a b : Ty) : Solve Ty := do
  if a != b then atSite s "S_TYPE" s!"incompatible contracts {a} and {b}; use an explicit conversion"
  return a

def specify (s : Site) (v : Var) (ty : Ty) : Solve Unit := do
  let i ← root v
  if let some old := (← get).parents[i]!.type then discard <| combine s old ty
  else modify fun q => {q with parents := q.parents.modify i ({· with type := some ty})}

def unify (s : Site) (x y : Var) : Solve Unit := do
  let a ← root x; let b ← root y
  if a == b then return
  let nodes := (← get).parents
  let ca := nodes[a]!; let cb := nodes[b]!
  match ca.type,cb.type with
  | some l,some r => discard <| combine s l r; return
  | some _,none => modify fun st => {st with parents := st.parents.set! b {cb with parent := a}}; return
  | none,some _ => modify fun st => {st with parents := st.parents.set! a {ca with parent := b}}; return
  | none,none => pure ()
  let (p,q,cp,cq) := if ca.rank >= cb.rank then (a,b,ca,cb) else (b,a,cb,ca)
  let pnode := {cp with type := cp.type <|> cq.type, rank := if cp.rank == cq.rank then cp.rank+1 else cp.rank}
  modify fun st => {st with parents := st.parents.set! p pnode |>.set! q {cq with parent := p}}

def known (s : Site) (v : Var) (message : String := "unresolved numeric contract; add an annotation") : Solve Ty := do
  let some ty ← typeOf v | atSite s "S_INFERENCE" message
  return ty

def require (c : Constraint) : Solve Unit := modify fun q => {q with constraints := q.constraints.push (q.path,c)}

private def track (s : Site) : Solve Unit := do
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
  let q ← get
  if q.scope.contains t.text then atSite t.toSite "S_DUPLICATE" "duplicate local binding"
  set {q with locals := q.locals.insert t.text ⟨t,v,index,parameter,false⟩, scope := q.scope.insert t.text,
              bindings := q.bindings.insert t.toSite.key v, origins := q.origins.insert t.toSite.key t}

def nested (action : Solve α) : Solve α := do
  let q ← get
  modify fun st => {st with scope := {}}
  let result ← action
  modify fun st => {st with scope := q.scope, locals := q.locals}
  return result

/-- Only a successful launch introduces a lexical obligation. Its payload
    has an ordinary inference variable, but the observation has no value ABI. -/
def bindObservation (t : Token) : Solve Var := do
  let v ← fresh
  let q ← get
  if q.scope.contains t.text then atSite t.toSite "S_DUPLICATE" "duplicate observation"
  set {q with locals := q.locals.insert t.text {token := t, var := v, observation := true}
              scope := q.scope.insert t.text, pending := q.pending.insert t.text
              origins := q.origins.insert t.toSite.key t}
  return v

def awaitObservation (t : Token) : Solve Var := do
  let q ← get
  let some l := q.locals[t.text]? | atSite t.toSite "S_SCOPE" s!"unknown observation '{t.text}'"
  unless l.observation && q.pending.contains t.text do
    atSite t.toSite "S_SCOPE" s!"'{t.text}' is not a live observation of this scope"
  if q.inside != q.taskDepth then
    atSite t.toSite "S_SCOPE" "a loop cannot consume an observation created outside it"
  set {q with pending := q.pending.erase t.text, origins := q.origins.insert t.toSite.key l.token}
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
    if n > bound then atSite s overflow s!"literal exceeds unsigned transport or position bound {bound}"
    discard <| note s (← fresh (some .rawWord))
    return true
  if let .unary op (.literal _ n) := e then
    if op.text == "-" && n != 0 then atSite op.toSite "S_UNSUPPORTED" "negative literal position or shift count"
  return false

def checkConstraint (path : String) (c : Constraint) : Solve Unit := do
  modify fun q => {q with path}
  let q ← get
  let env := q.env
  match c with
  | .numeric s v =>
    let ty ← known s v
    unless q.numeric ty do atSite s "S_TYPE" s!"numeric operation requires a numeric domain, found {ty}"
  | .scalar s v =>
    let ty ← known s v
    unless env.isScalar ty || q.binder? == some ty do atSite s "S_TYPE" s!"expected a scalar value, found {ty}"
  | .wrapping s v =>
    let ty ← known s v
    if q.binder? == some ty then return ← modify fun st => {st with needs := st.needs.fullWord}
    unless (env.domain ty).any (fun d => d.lower == 0 && d.upper == (Int.ofNat (UInt64.size-1))) do
      atSite s "S_TYPE" "wrapping arithmetic requires an unsigned full-word domain"
  | .signed s v =>
    let ty ← known s v
    if q.binder? == some ty then return ← modify fun st => {st with needs := st.needs.signed}
    unless (env.domain ty).any (·.lower < 0) do atSite s "S_UNSUPPORTED" "unary negation requires a negative-bearing domain"
  | .bindable s v | .assignable s v =>
    let ty ← known s v
    if ty matches .view _ | .host _ | .hostSlice _ | .text then atSite s "S_VIEW" "an incoming view cannot be stored or rebound"

  | .count s v =>
    let ty ← known s v "unresolved count domain; add a nominal annotation or context"
    if q.binder? == some ty then return ← modify fun st => {st with needs := st.needs.zeroBased}
    unless (env.domain ty).any (fun d => d.lower == 0 && d.upper <= (Int.ofNat (UInt64.size-1))) do
      atSite s "S_TYPE" "count iteration requires a zero-based numeric domain"

end Vive.Surface.Elaboration
