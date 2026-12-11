-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Pass
import Vive.Surface.Elaboration.Numeric
import Vive.Surface.Elaboration.Unification

namespace Vive.Surface.Elaboration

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

abbrev Conversion := String × Site × Var × Ty

structure Problem where
  env : TypeEnv
  /-- Only set during isolated package scheme admission. No abstract value
      enters an instance, ABI, or lowering. -/
  binder? : Option Ty := none
  needs : NumericRequirements := {}
  externalNames : Std.HashSet String := {}
  path : String := ""
  heads : StatementHeads := {}
  store : Unification.Store := {}
  signatures : Std.HashMap String Signature := {}
  templates : Std.HashMap String NumericTemplate := {}
  templateCalls : Array TemplateCall := #[]
  functionName : String := ""
  tags : Std.HashSet String := {}
  constraints : Array (String × Constraint) := #[]
  defaults : Array Conversion := #[]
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

abbrev Solve := Pass Problem

def atSite (s : Site) (code msg : String) : Solve α := do
  liftM <| failAt (← get).path s code msg

def fresh (type : Option Ty := none) : Solve Var := modifyGet fun q =>
  let (i,store) := q.store.fresh type
  (i,{q with store})

def root (v : Var) : Solve Var := modifyGet fun q =>
  let (i,store) := q.store.root v
  (i,{q with store})

def typeOf (v : Var) : Solve (Option Ty) := modifyGet fun q =>
  let (ty,store) := q.store.typeOf v
  (ty,{q with store})

def incompatible (s : Site) (a b : Ty) : Solve α :=
  atSite s "S_TYPE" s!"incompatible contracts {a} and {b}; use an explicit conversion"

def combine (s : Site) (a b : Ty) : Solve Ty := do
  if a != b then incompatible s a b
  return a

def equate (s : Site) (e : Unification.Equation) : Solve Unit := fun q =>
  match q.store.solve e with
  | .ok store => .ok () {q with store}
  | .error c => incompatible s c.left c.right {q with store := c.state}

def specify (s : Site) (v : Var) (ty : Ty) : Solve Unit := equate s (.exact v ty)
def unify (s : Site) (x y : Var) : Solve Unit := equate s (.equal x y)

def known (s : Site) (v : Var) (message : String := "unresolved numeric contract; add an annotation") : Solve Ty := do
  let some ty ← typeOf v | atSite s "S_INFERENCE" message
  return ty

def require (c : Constraint) : Solve Unit := modify fun q => {q with constraints := q.constraints.push (q.path,c)}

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
    if n > bound then atSite s.toSite overflow s!"literal exceeds unsigned transport or position bound {bound}"
    discard <| note s.toSite (← fresh (some .rawWord))
    return true
  if let .unary op (.literal _ n) := e then
    if op.text == "-" && n != 0 then atSite op.toSite "S_UNSUPPORTED" "negative literal position or shift count"
  return false

def Constraint.subject : Constraint → Site × Var
  | .numeric s i | .scalar s i | .signed s i | .wrapping s i
  | .count s i | .assignable s i | .bindable s i => (s,i)

def Storable : Ty → Prop
  | .named _ | .result .. | .rawWord => True
  | .view _ | .host _ | .hostSlice _ | .text => False

instance : Decidable (Storable t) := by cases t <;> unfold Storable <;> infer_instance

/-- Closed uses check the actual type. Uses of a rigid numeric parameter
    accumulate requirements for all its eventual instantiations. -/
def Constraint.checkType (c : Constraint) (env : TypeEnv) (binder? : Option Ty)
    (needs : NumericRequirements) (ty : Ty) : Except (String × String) NumericRequirements :=
  let symbolic := binder? == some ty
  match c with
  | .numeric .. =>
    if symbolic || (env.domain ty).isSome then .ok needs
    else .error ("S_TYPE", s!"numeric operation requires a numeric domain, found {ty}")
  | .scalar .. =>
    if symbolic || env.isScalar ty then .ok needs
    else .error ("S_TYPE", s!"expected a scalar value, found {ty}")
  | .wrapping .. =>
    if symbolic then .ok needs.fullWord
    else if (env.domain ty).any (fun d => d.lower == 0 && d.upper == Int.ofNat (UInt64.size-1)) then .ok needs
    else .error ("S_TYPE", "wrapping arithmetic requires an unsigned full-word domain")
  | .signed .. =>
    if symbolic then .ok needs.signed
    else if (env.domain ty).any (·.lower < 0) then .ok needs
    else .error ("S_UNSUPPORTED", "unary negation requires a negative-bearing domain")
  | .bindable .. | .assignable .. =>
    if Storable ty then .ok needs
    else .error ("S_VIEW", "an incoming view cannot be stored or rebound")
  | .count .. =>
    if symbolic then .ok needs.zeroBased
    else if (env.domain ty).any (fun d => d.lower == 0 && d.upper <= Int.ofNat (UInt64.size-1)) then .ok needs
    else .error ("S_TYPE", "count iteration requires a zero-based numeric domain")

def checkConstraint (path : String) (c : Constraint) : Solve Unit := fun q =>
  let (site,i) := c.subject
  let (ty,store) := q.store.typeOf i
  let q := {q with path, store}
  match ty with
  | none =>
    let message := if c matches .count .. then "unresolved count domain; add a nominal annotation or context"
      else "unresolved numeric contract; add an annotation"
    atSite site "S_INFERENCE" message q
  | some t =>
    match c.checkType q.env q.binder? q.needs t with
    | .error (code,message) => atSite site code message q
    | .ok needs => .ok () {q with needs}

def checkUses (uses : Array (String × Constraint)) : Solve Unit :=
  uses.foldlM (fun _ (path,c) => checkConstraint path c) ()

namespace Defaults
open Unification

/-- Choose hints only for classes that were undetermined before defaulting.
    Installing a hint during this pass would hide later conflicting hints. -/
def collect (state : Store × List Conversion) (hint : Conversion) : Store × List Conversion :=
  let (ty,store) := state.1.typeOf hint.2.2.1
  (store,if ty.isNone then hint :: state.2 else state.2)

def apply (s : Store) (hint : Conversion) : Except String Store :=
  let (path,site,v,ty) := hint
  match s.solve (.exact v ty) with
  | .ok store => .ok store
  | .error _ => failAt path site "S_INFERENCE" "ambiguous conversion operand contract; add an annotation"

def solve (s : Store) (ds : Array Conversion) : Except String Store :=
  let (store,hints) := ds.foldl collect (s,[])
  hints.reverse.foldlM apply store

end Defaults

def solveConstraints : Solve Unit := fun q =>
  match Defaults.solve q.store q.defaults with
  | .error reason => .error reason q
  | .ok store => checkUses q.constraints {q with store}

end Vive.Surface.Elaboration
