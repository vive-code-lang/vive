-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.CheckedIndex
import Vive.Surface.Elaboration.Numeric
import Vive.Surface.Elaboration.CallClosure
import Vive.Surface.Lanes
import Vive.Surface.Elaboration.Environment
import Vive.Surface.Resolve.Rewrite

namespace Vive.Surface.Elaboration.Templates

/-- Dotted bounds are scalar reads and introduce no procedure reference. -/
def boundRead (path : String) (field : Token) (valid : Bool) (value : α) : Except String α :=
  if valid then .ok value else
    failAt path field.toSite "S_UNSUPPORTED" "numeric templates require pure scalar expressions. A bound needs a visible integer domain"

/-- Read admissible scalar syntax in lexical order. A conversion to
    the binder contributes only the references in its arguments. -/
def readExpr (path binder : String) (calls : Array Token) (e : Expr) : Except String (Array Token) := do
  match e with
  | .literal .. | .boolean .. | .name _ => return calls
  | .unary _ a => readExpr path binder calls a
  | .binary _ a b => readExpr path binder (← readExpr path binder calls a) b
  | .call t args =>
    let calls := if t.text == binder then calls else calls.push t
    args.foldlM (readExpr path binder) calls
  | .matchValue _ value arms =>
    let calls ← readExpr path binder calls value
    arms.foldlM (fun calls row => readExpr path binder calls row.2.2.2) calls
  | .field owner field => boundRead path field (endpointHead? owner field).isSome calls
  | _ => failAt path e.site "S_UNSUPPORTED" "numeric templates require pure scalar expressions"
termination_by sizeOf e
decreasing_by
  all_goals try decreasing_tactic
  all_goals have h := Array.sizeOf_lt_of_mem (show row ∈ arms by assumption)
  all_goals rcases row with ⟨_,_,_,_⟩
  all_goals simp at h ⊢; omega

def readStmt (path binder : String) (calls : Array Token) (stmt : Stmt) : Except String (Array Token) := do
  match stmt with
  | .bind _ _ e | .assign _ e | .ret _ (some e) => readExpr path binder calls e
  | .branch e yes no =>
    let calls ← readExpr path binder calls e
    let calls ← yes.foldlM (readStmt path binder) calls
    no.foldlM (readStmt path binder) calls
  | .loop e b | .count _ e b =>
    let calls ← readExpr path binder calls e
    b.foldlM (readStmt path binder) calls
  | .transfer _ => return calls
  | _ => failAt path stmt.site "S_UNSUPPORTED" "numeric templates require ordinary scalar statements"
termination_by sizeOf stmt

/-- Reserved operations are lexical primitives when the call has no
    declared target. Imported lane members have ordinary signatures. -/
def lane? (env : TypeEnv) (declared : String → Bool) (t : Token) : Option Core.IR.LaneOp := do
  let op ← Lanes.parse? t
  let name := t.text
  guard (!declared name && !env.signatures.contains name && !env.isRecord (env.asType name))
  return op

/-- Domain conversions and lane primitives contribute no procedure edge. -/
def calls (env : TypeEnv) (template : NumericTemplate) (declared : String → Bool := fun _ => false) :
    Except String (Array String) := do
  let .function {body := .statements body,..} := template.decl.value
    | failAt template.path template.binder.toSite "S_UNSUPPORTED" "numeric templates require an ordinary Source body"
  return (← body.foldlM (readStmt template.path template.binder.text) #[]).filterMap fun t =>
    if !env.converts t && (lane? env declared t).isNone then some t.text else none

def annotation (env : TypeEnv) (path binder : String) (t : Token) : Except String Unit := do
  if t.text == binder then return
  let ty := env.annotation t.text
  validateType env path t.toSite ty
  unless env.isScalar ty do
    failAt path t.toSite "S_UNSUPPORTED" "numeric scheme local annotations require the binder or a closed scalar"

abbrev Definitions := Std.HashMap String FunctionDecl
abbrev Names := Std.HashSet String

def checkHead (env : TypeEnv) (definitions : Definitions) (path binder : String)
    (t : Token) (args : Array Expr) : Except String Unit := do
  if t.text == binder || env.converts t then
    unless args.size == 1 do failAt path t.toSite "S_ARITY" "domain conversion expects one argument"
  else if let some op := lane? env definitions.contains t then
    Lanes.validate path t op args
  else
    let some fn := definitions[t.text]? | failAt path t.toSite "S_NAME" s!"unknown function {t.text}"
    unless fn.params.size == args.size do
      failAt path t.toSite "S_ARITY" s!"{t.text} expects {fn.params.size} arguments"

structure Locals where
  visible : Names := {}
  bound : Names := {}
  indices : Names := {}
  terminal : Bool := false

def Locals.child (s : Locals) : Locals := {visible := s.visible, indices := s.indices}

def Locals.count (s : Locals) (t : Token) : Locals :=
  {visible := s.visible.insert t.text, bound := ({} : Names).insert t.text, indices := s.indices.insert t.text}

def introduce (path : String) (s : Locals) (t : Token) : Except String Locals := do
  if s.bound.contains t.text then failAt path t.toSite "S_DUPLICATE" "duplicate local binding"
  return {s with visible := s.visible.insert t.text, bound := s.bound.insert t.text, indices := s.indices.erase t.text}

def pattern (path : String) (locals : Names) (names : Array Token) : Except String Names := do
  let s ← names.foldlM (fun s t => if t.text == "_" then pure s else introduce path s t) {visible := locals}
  return s.visible

mutual
  def scopedExpression (env : TypeEnv) (definitions : Definitions) (path binder : String)
      (locals : Names) (e : Expr) : Except String Unit := do
    match e with
    | .literal .. | .boolean .. => pure ()
    | .name t =>
      unless locals.contains t.text do failAt path t.toSite "S_NAME" s!"unbound name {t.text}"
    | .unary _ a => scopedExpression env definitions path binder locals a
    | .binary _ a b =>
      scopedExpression env definitions path binder locals a
      scopedExpression env definitions path binder locals b
    | .call t args =>
      checkHead env definitions path binder t args
      for a in args do scopedExpression env definitions path binder locals a
    | .matchValue _ value arms =>
      scopedExpression env definitions path binder locals value
      for row in arms do scopedArm env definitions path binder locals row
    | .field owner field =>
      boundRead path field (env.endpoint? locals.contains (some (.named binder)) owner field).isSome ()
    | _ => failAt path e.site "S_UNSUPPORTED" "numeric templates require pure scalar expressions"
  termination_by sizeOf e

  def scopedArm (env : TypeEnv) (definitions : Definitions) (path binder : String) (locals : Names) :
      Token × Array Token × Token × Expr → Except String Unit
    | (_, names, _, arm) => do
      let visible ← pattern path locals names
      scopedExpression env definitions path binder visible arm
  termination_by row => sizeOf row
end

/-- Public preflight checks lexical validity before a numeric domain is
    requested. Both arms must transfer control for a branch to be terminal.
    Nested declarations are local to their block. -/
def scopedStatement (env : TypeEnv) (definitions : Definitions) (path binder : String)
    (depth : Nat) (s : Locals) (stmt : Stmt) : Except String Locals := do
  if s.terminal then return ← failAt path stmt.site "S_UNSUPPORTED" "unreachable statements are outside scalar-0"
  match stmt with
  | .bind t ty e =>
    if let some ty := ty then annotation env path binder ty
    scopedExpression env definitions path binder s.visible e
    introduce path s t
  | .assign t e =>
    unless s.visible.contains t.text do failAt path t.toSite "S_NAME" s!"unbound name {t.text}"
    if s.indices.contains t.text then failAt path t.toSite "S_CONTROL" "count iteration indices cannot be assigned"
    scopedExpression env definitions path binder s.visible e
    return s
  | .ret _ (some e) =>
    scopedExpression env definitions path binder s.visible e
    return {s with terminal := true}
  | .branch e yes no =>
    scopedExpression env definitions path binder s.visible e
    let y ← yes.foldlM (scopedStatement env definitions path binder depth) s.child
    let n ← no.foldlM (scopedStatement env definitions path binder depth) s.child
    return {s with terminal := y.terminal && n.terminal}
  | .loop e xs =>
    scopedExpression env definitions path binder s.visible e
    discard <| xs.foldlM (scopedStatement env definitions path binder (depth+1)) s.child
    return s
  | .count t e xs =>
    scopedExpression env definitions path binder s.visible e
    discard <| xs.foldlM (scopedStatement env definitions path binder (depth+1)) (s.count t)
    return s
  | .transfer t =>
    if depth == 0 then failAt path t.toSite "S_CONTROL" s!"{t.text} outside a loop"
    return {s with terminal := true}
  | _ => failAt path stmt.site "S_UNSUPPORTED" "numeric templates require ordinary scalar statements"
termination_by sizeOf stmt

def preflight (env : TypeEnv) (definitions : Definitions) (template : NumericTemplate) : Except String Unit := do
  let .function fn := template.decl.value | unreachable!
  let .statements body := fn.body | unreachable!
  let locals ← fn.params.foldlM (fun s p => introduce template.path s p.name) {}
  let result ← body.foldlM (scopedStatement env definitions template.path template.binder.text 0) locals
  unless result.terminal do
    failAt template.path template.decl.name.toSite "S_RETURN" "function can finish without returning a value"

def resultType (env : TypeEnv) (path : String) (binder : Token) (result : Option TypeRef) :
    Except String (Option Ty) :=
  match result with
  | some (.named name) =>
    if name.text == binder.text then pure none
    else if Intrinsic.boolean name.text && !env.declared name.text then pure (some (.named "Bool"))
    else failAt path name.toSite "S_UNSUPPORTED" "numeric template result must be its type parameter or intrinsic Bool"
  | _ => failAt path binder.toSite "S_UNSUPPORTED" "numeric template result must be its type parameter or intrinsic Bool"

def inputType (env : TypeEnv) (path : String) (binder : Token) (publicNames : Std.HashSet String)
    (exported : Bool) (p : ParamDecl) : Except String (Option Ty) := do
  let some ref := p.type | unreachable!
  if let .named name := ref then
    if name.text == binder.text then return none
  -- Check the written type before its scalar kind, for the ordinary
  -- unknown-name diagnostic. The lexical binder takes precedence.
  let closed := env.resolve ref
  validateType env path p.name.toSite closed
  unless env.isScalar closed do
    failAt path p.name.toSite "S_UNSUPPORTED" "numeric template auxiliary parameters require closed scalar contracts"
  if exported then
    if let .named name := closed then
      if env.declared name && !publicNames.contains name then
        failAt path p.name.toSite "S_VISIBILITY" s!"public signature exposes private type {name}"
  return some closed

def headerForm (fn : FunctionDecl) :=
  fn.typeParameters.size == 1 && fn.effects.isNone && (fn.result matches some (.named _)) &&
    (fn.body matches .statements _) && fn.params.all (fun p => p.mode == .value && p.type.isSome)

/-- Record which positions share a fresh binder at each request. -/
def header (env : TypeEnv) (publicNames : Std.HashSet String) (path : String) (decl : Decl) :
    Except String (Option NumericTemplate) := do
  let .function fn := decl.value | return none
  let some binder := fn.typeParameters[0]? | return none
  unless headerForm fn do
    failAt path binder.toSite "S_UNSUPPORTED" "numeric templates require one numeric binder and explicit value contracts"
  let resultType ← resultType env path binder fn.result
  let parameterTypes ← fn.params.mapM (inputType env path binder publicNames (publicNames.contains decl.name.text))
  return some {path,decl,binder,parameterTypes,resultType}

def register (env : TypeEnv) (publicNames : Std.HashSet String) (path : String)
    (table : Std.HashMap String NumericTemplate) (decl : Decl) : Except String (Std.HashMap String NumericTemplate) := do
  let some template ← header env publicNames path decl | return table
  return table.insert decl.name.text template

def headers (sources : Array (String × ParsedModule)) (env : TypeEnv) (publicNames : Std.HashSet String) :
    Except String (Std.HashMap String NumericTemplate) :=
  sources.foldlM (fun table (path, m) => m.declarations.foldlM (register env publicNames path) table) {}

def definitions (sources : Array (String × ParsedModule)) : Definitions :=
  sources.foldl (fun table (_,m) => m.declarations.foldl (fun table d =>
    match d.value with
    | .function fn => table.insert d.name.text fn
    | _ => table) table) {}

/-- Direct ordinary callees must already have explicit argument
    contracts when instantiation begins. -/
def checkCallee (definitions : Definitions) (templates : Std.HashMap String NumericTemplate)
    (template : NumericTemplate) (name : String) : Except String Unit := do
  if templates.contains name then return
  if let some fn := definitions[name]? then
    unless fn.params.all (·.type.isSome) do
      failAt template.path template.binder.toSite "S_SIGNATURE" "numeric template callees require explicit parameter contracts"

def verify (env : TypeEnv) (definitions : Definitions) (publicNames : Names)
    (templates : Std.HashMap String NumericTemplate) (template : NumericTemplate) : Except String Unit := do
  if publicNames.contains template.decl.name.text then preflight env definitions template
  for name in (← calls env template definitions.contains) do
    checkCallee definitions templates template name

def collect (sources : Array (String × ParsedModule)) (env : TypeEnv)
    (publicNames : Std.HashSet String := {}) : Except String (Std.HashMap String NumericTemplate) := do
  let templates ← headers sources env publicNames
  let defs := definitions sources
  for (_,template) in templates do verify env defs publicNames templates template
  return templates

def substitute (binder : String) (argument : Ty) (t : Token) : Token :=
  if t.text == binder then {t with text := argument.spelling,role := .numeric} else t

def typeRef (binder : String) (argument : Ty) (ref : TypeRef) : TypeRef :=
  ref.mapNamesM (m := Id) (substitute binder argument)

def rewrite (binder : String) (argument : Ty) : NameRewrite := {
  call := fun t => pure (substitute binder argument t)
  annotation := fun t => pure (substitute binder argument t)
  selector := fun owner field => pure <|
    if (endpointHead? owner field).any (fun (name,label) => label.isNone && name.text == binder)
    then .endpoint argument.spelling else field.role
}

/-- A closed instance preserves authored sites; only lexical type references change. -/
def instantiate (template : NumericTemplate) (argument : Ty) (name : String) : Except String Decl := do
  let .function fn := template.decl.value | unreachable!
  let .statements body := fn.body | unreachable!
  let body ← body.mapM (rewrite template.binder.text argument).stmt
  let fn := {fn with
    typeParameters := #[]
    params := fn.params.map (fun p => {p with type := p.type.map (typeRef template.binder.text argument)})
    result := fn.result.map (typeRef template.binder.text argument)
    body := .statements body}
  return {template.decl with name := {template.decl.name with text := name},value := .function fn,isPublic := false}

/-- Internal Result transport does not change numeric template signatures.
    Named sums, records and owning payloads retain their prior profile fence. -/
def scalarOrResult (env : TypeEnv) : Ty → Bool
  | .result ok error => env.isScalar ok && env.isScalar error
  | ty => env.isScalar ty

def inspectChecked (env : TypeEnv) (context : String) (valueAllowed parameterAllowed : Option (Ty → Bool))
    (f : CheckedFunction) : Except String Unit := do
  let admittedValue := valueAllowed.getD (scalarOrResult env)
  let admittedParameter := parameterAllowed.getD env.isScalar
  let annotatedEffects := match f.decl.value with
    | .function fn => fn.effects.any (!·.isEmpty)
    | _ => true
  let valueModes := parameterAllowed.isNone || (match f.decl.value with
    | .function fn => fn.params.all (fun p => p.mode == .value)
    | _ => false)
  unless f.effects.isEmpty && (f.decl.value matches .function {body := .statements _,..}) &&
      !annotatedEffects && valueModes &&
      admittedValue f.result && f.params.all (fun p => admittedParameter p.2) &&
      f.exprs.fold (fun ok _ info => ok && admittedValue info.type) true do
    let requirement :=
      if parameterAllowed.isSome then
        " require effect-free Source callees with admitted closed value parameters and results"
      else if valueAllowed.isSome then
        " require effect-free Source callees with scalar parameters and admitted closed values"
      else " require pure scalar Source callees or scalar-payload Result computations"
    failAt f.path f.decl.name.toSite "S_UNSUPPORTED" (context ++ requirement)

def enqueueChecked (index : CallClosure.Index CheckedFunction) (context : String) (f : CheckedFunction)
    (pending : List String) (callee : String) : Except String (List String) :=
  if index.contains callee then pure (callee :: pending)
  else failAt f.path f.decl.name.toSite "S_UNSUPPORTED" (context ++ " cannot call an external provider")

def checkedStep (env : TypeEnv) (index : CallClosure.Index CheckedFunction) (context : String)
    (valueAllowed parameterAllowed : Option (Ty → Bool)) : CallClosure.Visit CheckedFunction :=
  fun f pending roots => do
    inspectChecked env context valueAllowed parameterAllowed f
    let next ← f.calls.foldlM (enqueueChecked index context f) pending
    return (next,roots)

/-- Pure Source closure. Numeric callers retain independent scalar parameter
    and scalar/Result value defaults. Other checked callers supply their admitted
    value and value-parameter predicates. Actuals keep their effects and order. -/
def checkPure (env : TypeEnv) (functions : Array CheckedFunction) (instances : Std.HashSet String)
    (context : String := "numeric template bodies")
    (valueAllowed : Option (Ty -> Bool) := none)
    (parameterAllowed : Option (Ty -> Bool) := none) : Except String Unit := do
  let index := checkedIndex functions
  discard <| CallClosure.walk index (checkedStep env index context valueAllowed parameterAllowed) {} instances.toList {}

def publicStep (env : TypeEnv) (templates : CallClosure.Index NumericTemplate) : CallClosure.Visit NumericTemplate :=
  fun t pending roots => do
    let refs ← calls env t templates.contains
    return refs.foldl (fun (queue, roots) target =>
      if templates.contains target then (target :: queue, roots)
      else (queue, roots.insert target)) (pending,roots)

def publicRoots (templates : CallClosure.Index NumericTemplate) (publicNames : Names) : List String :=
  templates.toList.filterMap fun (name,_) => if publicNames.contains name then some name else none

/-- An uninstantiated public scheme cannot hide an effectful/provider callee.
    Template-to-template edges are traversed before seeding the same checked
    ordinary-callee predicate used for real closed instances. -/
def checkPublicPure (env : TypeEnv) (functions : Array CheckedFunction)
    (templates : Std.HashMap String NumericTemplate) (publicNames : Std.HashSet String) : Except String Unit := do
  let roots ← CallClosure.walk templates (publicStep env templates) {} (publicRoots templates publicNames) {}
  checkPure env functions roots

def exportOne (env : TypeEnv) (templates : CallClosure.Index NumericTemplate) (t : NumericTemplate) :
    Except String NumericScheme := do
  let refs ← calls env t templates.contains
  return {path := t.path,decl := t.decl,calls := refs}

def exported (env : TypeEnv) (templates : CallClosure.Index NumericTemplate) (publicNames : Names) :
    Except String (Array NumericScheme) :=
  templates.foldM (fun out k t =>
    if publicNames.contains k then out.push <$> exportOne env templates t else pure out) #[]

end Vive.Surface.Elaboration.Templates
