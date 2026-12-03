-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Solver
import Vive.Surface.Lanes
import Vive.Surface.Elaboration.Environment
import Vive.Surface.Resolve.Rewrite

namespace Vive.Surface.Elaboration.Templates

private partial def expression (path binder : String) (e : Expr) : Except String (Array Token) := do
  match e with
  | .literal .. | .boolean .. | .name _ => return #[]
  | .unary _ a => expression path binder a
  | .binary _ a b => return (← expression path binder a) ++ (← expression path binder b)
  | .call t args =>
    let mut calls := if t.text == binder then #[] else #[t]
    for arg in args do calls := calls ++ (← expression path binder arg)
    return calls
  | .matchValue _ value arms =>
    let mut calls ← expression path binder value
    for (_,_,_,arm) in arms do calls := calls ++ (← expression path binder arm)
    return calls
  | _ => failAt path e.site "S_UNSUPPORTED" "numeric templates require pure scalar expressions"

private partial def statements (path binder : String) (body : Array Stmt) : Except String (Array Token) := do
  let mut calls := #[]
  for stmt in body do
    match stmt with
    | .bind _ _ e | .assign _ e | .ret _ (some e) =>
      calls := calls ++ (← expression path binder e)
    | .branch e yes no =>
      calls := calls ++ (← expression path binder e) ++ (← statements path binder yes) ++ (← statements path binder no)
    | .loop e b | .count _ e b =>
      calls := calls ++ (← expression path binder e) ++ (← statements path binder b)
    | .transfer _ => pure ()
    | _ => failAt path stmt.site "S_UNSUPPORTED" "numeric templates require ordinary scalar statements"
  return calls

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
  return (← statements template.path template.binder.text body).filterMap fun t =>
    if (env.domain (env.asType t.text)).isNone && (lane? env declared t).isNone then some t.text else none

private def annotation (env : TypeEnv) (path binder : String) (t : Token) : Except String Unit := do
  if t.text == binder then return
  let ty := env.annotation t.text
  validateType env path t.toSite ty
  unless env.isScalar ty do
    failAt path t.toSite "S_UNSUPPORTED" "numeric scheme local annotations require the binder or a closed scalar"

mutual
  private partial def scopedExpression (env : TypeEnv) (definitions : Std.HashMap String FunctionDecl)
      (path binder : String) (locals : Std.HashSet String) (e : Expr) : Except String Unit := do
    match e with
    | .literal .. | .boolean .. => pure ()
    | .name t =>
      unless locals.contains t.text do failAt path t.toSite "S_NAME" s!"unbound name {t.text}"
    | .unary _ a => scopedExpression env definitions path binder locals a
    | .binary _ a b =>
      scopedExpression env definitions path binder locals a
      scopedExpression env definitions path binder locals b
    | .call t args =>
      if t.text == binder || (env.domain (env.asType t.text)).isSome then
        unless args.size == 1 do failAt path t.toSite "S_ARITY" "domain conversion expects one argument"
      else if let some op := lane? env definitions.contains t then
        Lanes.validate path t op args
      else
        let some fn := definitions[t.text]?
          | failAt path t.toSite "S_NAME" s!"unknown function {t.text}"
        unless fn.params.size == args.size do
          failAt path t.toSite "S_ARITY" s!"{t.text} expects {fn.params.size} arguments"
      for a in args do scopedExpression env definitions path binder locals a
    | .matchValue _ value arms =>
      scopedExpression env definitions path binder locals value
      for (_,names,_,arm) in arms do
        let mut visible := locals
        let mut bound : Std.HashSet String := {}
        for name in names do
          if name.text == "_" then continue
          if bound.contains name.text then failAt path name.toSite "S_DUPLICATE" "duplicate local binding"
          bound := bound.insert name.text
          visible := visible.insert name.text
        scopedExpression env definitions path binder visible arm
    | _ => failAt path e.site "S_UNSUPPORTED" "numeric templates require pure scalar expressions"

  /-- This checks lexical validity without choosing a representative domain.
      Numeric constraints/constant results remain per-closed-instance judgments. -/
  private partial def scopedStatements (env : TypeEnv) (definitions : Std.HashMap String FunctionDecl)
      (path binder : String) (visible scope indices : Std.HashSet String) (depth : Nat)
      (body : Array Stmt) : Except String Bool := do
    let mut locals := visible
    let mut bound := scope
    let mut indices := indices
    let mut terminal := false
    for stmt in body do
      if terminal then failAt path stmt.site "S_UNSUPPORTED" "unreachable statements are outside scalar-0"
      match stmt with
      | .bind t ty e =>
        if let some ty := ty then annotation env path binder ty
        scopedExpression env definitions path binder locals e
        if bound.contains t.text then failAt path t.toSite "S_DUPLICATE" "duplicate local binding"
        locals := locals.insert t.text
        bound := bound.insert t.text
        indices := indices.erase t.text
      | .assign t e =>
        unless locals.contains t.text do failAt path t.toSite "S_NAME" s!"unbound name {t.text}"
        if indices.contains t.text then failAt path t.toSite "S_CONTROL" "count iteration indices cannot be assigned"
        scopedExpression env definitions path binder locals e
      | .ret _ (some e) =>
        scopedExpression env definitions path binder locals e
        terminal := true
      | .branch e yes no =>
        scopedExpression env definitions path binder locals e
        let y ← scopedStatements env definitions path binder locals {} indices depth yes
        let n ← scopedStatements env definitions path binder locals {} indices depth no
        terminal := y && n
      | .loop e xs =>
        scopedExpression env definitions path binder locals e
        discard <| scopedStatements env definitions path binder locals {} indices (depth+1) xs
      | .count t e xs =>
        scopedExpression env definitions path binder locals e
        discard <| scopedStatements env definitions path binder (locals.insert t.text)
          (({} : Std.HashSet String).insert t.text) (indices.insert t.text) (depth+1) xs
      | .transfer t =>
        if depth == 0 then failAt path t.toSite "S_CONTROL" s!"{t.text} outside a loop"
        terminal := true
      | _ => failAt path stmt.site "S_UNSUPPORTED" "numeric templates require ordinary scalar statements"
    return terminal
end

private def preflight (env : TypeEnv) (definitions : Std.HashMap String FunctionDecl)
    (template : NumericTemplate) : Except String Unit := do
  let .function fn := template.decl.value | unreachable!
  let .statements body := fn.body | unreachable!
  -- Source parsing bounds expressions/blocks at 48/32, tokens at 8192/file,
  -- and imports at 32 modules/256 KiB. This lexical walk never expands calls.
  let mut locals : Std.HashSet String := {}
  for p in fn.params do
    if locals.contains p.name.text then
      failAt template.path p.name.toSite "S_DUPLICATE" "duplicate local binding"
    locals := locals.insert p.name.text
  unless ← scopedStatements env definitions template.path template.binder.text locals locals {} 0 body do
    failAt template.path template.decl.name.toSite "S_RETURN" "function can finish without returning a value"

def resultType (env : TypeEnv) (path : String) (binder : Token) (result : Option TypeRef) :
    Except String (Option Ty) :=
  match result with
  | some (.named name) =>
    if name.text == binder.text then pure none
    else if name.text == "Bool" && !env.declared name.text then pure (some (.named "Bool"))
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
      unless (name == "Bool" && !env.declared name) || publicNames.contains name do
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
  return some {path,decl,binder,arity := fn.params.size,parameterTypes,resultType}

def register (env : TypeEnv) (publicNames : Std.HashSet String) (path : String)
    (table : Std.HashMap String NumericTemplate) (decl : Decl) : Except String (Std.HashMap String NumericTemplate) := do
  let some template ← header env publicNames path decl | return table
  return table.insert decl.name.text template

def headers (sources : Array (String × ParsedModule)) (env : TypeEnv) (publicNames : Std.HashSet String) :
    Except String (Std.HashMap String NumericTemplate) :=
  sources.foldlM (fun table (path, m) => m.declarations.foldlM (register env publicNames path) table) {}

def collect (sources : Array (String × ParsedModule)) (env : TypeEnv)
    (publicNames : Std.HashSet String := {}) : Except String (Std.HashMap String NumericTemplate) := do
  let templates ← headers sources env publicNames
  -- Instantiation cannot retroactively choose monomorphic helper contracts.
  -- Direct ordinary callees must already have explicit argument contracts.
  let mut definitions : Std.HashMap String FunctionDecl := {}
  for (_,m) in sources do
    for d in m.declarations do
      if let .function fn := d.value then definitions := definitions.insert d.name.text fn
  for (_,template) in templates do
    if publicNames.contains template.decl.name.text then preflight env definitions template
    for name in (← calls env template definitions.contains) do
      if templates.contains name then continue
      if let some fn := definitions[name]? then
        unless fn.params.all (·.type.isSome) do
          failAt template.path template.binder.toSite "S_SIGNATURE" "numeric template callees require explicit parameter contracts"
  return templates

def substitute (binder : String) (argument : Ty) (t : Token) : Token :=
  if t.text == binder then {t with text := argument.spelling,constructorName := none} else t

def typeRef (binder : String) (argument : Ty) : TypeRef → TypeRef
  | .named n => .named (substitute binder argument n)
  | .result a b => .result (substitute binder argument a) (substitute binder argument b)
  | t => t

def rewrite (binder : String) (argument : Ty) : NameRewrite := {
  call := fun t => pure (substitute binder argument t)
  annotation := fun t => pure (substitute binder argument t)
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

/-- Pure Source closure. Numeric callers retain independent scalar parameter
    and scalar/Result value defaults. Other checked callers supply their admitted
    value and value-parameter predicates. Actuals keep their effects and order. -/
def checkPure (env : TypeEnv) (functions : Array CheckedFunction) (instances : Std.HashSet String)
    (context : String := "numeric template bodies")
    (valueAllowed : Option (Ty -> Bool) := none)
    (parameterAllowed : Option (Ty -> Bool) := none) : Except String Unit := do
  let admittedValue := valueAllowed.getD (scalarOrResult env)
  let admittedParameter := parameterAllowed.getD env.isScalar
  let index := functions.foldl (fun a f => a.insert f.decl.name.text f) ({} : Std.HashMap String CheckedFunction)
  let mut seen : Std.HashSet String := {}
  let mut pending := instances.toList
  while !pending.isEmpty do
    let name := pending.head!; pending := pending.tail!
    if seen.contains name then continue
    seen := seen.insert name
    let some f := index[name]? | throw s!"missing checked template callee {name}"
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
    for callee in f.calls do
      unless index.contains callee do
        failAt f.path f.decl.name.toSite "S_UNSUPPORTED" (context ++ " cannot call an external provider")
      pending := callee :: pending

/-- An uninstantiated public scheme cannot hide an effectful/provider callee.
    Template-to-template edges are traversed before seeding the same checked
    ordinary-callee predicate used for real closed instances. -/
def checkPublicPure (env : TypeEnv) (functions : Array CheckedFunction)
    (templates : Std.HashMap String NumericTemplate) (publicNames : Std.HashSet String) : Except String Unit := do
  let mut pending := templates.toList.filterMap fun (name,_) => if publicNames.contains name then some name else none
  let mut seen : Std.HashSet String := {}
  let mut roots : Std.HashSet String := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if seen.contains name then continue
    seen := seen.insert name
    let template := templates.get! name
    for callee in (← calls env template templates.contains) do
      if templates.contains callee then pending := callee :: pending
      else roots := roots.insert callee
  checkPure env functions roots

end Vive.Surface.Elaboration.Templates
