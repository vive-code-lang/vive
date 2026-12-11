-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Bindings
import Vive.Surface.Elaboration.Calls
import Vive.Surface.Lanes

namespace Vive.Surface.Elaboration.Calls

def viewArgument (s : Site) (actual required : Ty) : Solve Unit := do
  if actual != required && !(actual == .view .mutableBytes && required == .view .bytes) then
    atSite s "S_VIEW" "argument requires the declared view capability"

def checkValue (arg : Expr) (required : Option Ty) (mode : ParamMode) : Solve Unit := do
  match required with
  | some ty =>
    if (← get).env.isResource ty then
      unless (arg matches .name _) || (mode == .take && (arg matches .call .. | .propagate ..)) do
        atSite arg.site "S_RESOURCE" "a retained owner argument must name its binding"
      if mode == .value then atSite arg.site "S_RESOURCE" "owner inputs require an explicit access mode"
  | none =>
    if let .call name _ := arg then
      let q ← get
      if let some callee := q.signatures[name.text]? then
        if (← typeOf callee.result).any q.env.isOutcome then atSite arg.site "S_TYPE" "outcome arguments require a determined private parameter contract"
    if let .name t := arg then
      let loc ← lookup t
      if let some ty ← typeOf loc.var then
        if ty matches .host _ then atSite t.toSite "S_SIGNATURE" "host helper inputs require explicit annotations"
        if ty matches .view _ | .hostSlice _ then atSite t.toSite "S_VIEW" "incoming views require an explicit parameter contract"
        if (← get).env.isResource ty then atSite t.toSite "S_RESOURCE" "owner arguments require an explicit access mode"

/-- Choose the argument's value or place elaboration from the formal parameter. -/
@[inline] def argument (arg : Expr) (formal : Var) (mode : ParamMode)
    (value place : Solve Var) : Solve Unit := do
  match ← typeOf formal with
  | some (.view k) =>
    unless arg matches .name _ | .window (.name _) .. do atSite arg.site "S_VIEW" "view arguments must name an incoming root"
    let v ← place
    viewArgument arg.site (← known arg.site v) (.view k)
  | some (.host n) =>
    let v ← place
    let .name t := arg | atSite arg.site "S_VIEW" "a host input must name its original root"
    unless (← lookup t).parameter do atSite arg.site "S_VIEW" "captured host views cannot be helper actuals"
    if (← typeOf v).isNone then atSite arg.site "S_SIGNATURE" "host helper inputs require explicit host annotations"
    specify arg.site v (.host n)
  | required =>
    checkValue arg required mode
    discard value
    stored arg

abbrev Roots := Std.HashMap String Ty

/-- Exclusive and word-span inputs must use different roots.
    Read-only byte views may share an incoming root. -/
def reserve (call : Token) (arg : Expr) (roots : Roots) (type? : Option Ty) : Solve Roots := do
  let some ty := type? | return roots
  unless ty matches .view _ | .host _ do return roots
  let root := match arg with | .name n | .window (.name n) .. => some n | _ => none
  let some name := root | return roots
  if let some previous := roots[name.text]? then
    unless ty == .view .bytes && previous == .view .bytes do
      atSite call.toSite "S_VIEW" "exclusive or word-span arguments require distinct incoming roots"
  return roots.insert name.text ty

@[specialize] def procedure (t : Token) (args : Array Expr) (f : Signature)
    (value : (a : Expr) → a ∈ args → Option Var → Solve Var)
    (place : (a : Expr) → a ∈ args → Solve Var) : Solve Var := do
  if f.params.size != args.size then atSite t.toSite "S_ARITY" s!"{t.text} expects {f.params.size} arguments"
  let mut roots : Std.HashMap String Ty := {}
  for _mem : a in args, (_,p,mode) in f.params do
    argument a p mode (value a _mem (some p)) (place a _mem)
    roots ← reserve t a roots (← typeOf p)
  modify fun st => {st with calls := st.calls.insert t.text}
  note t.toSite f.result (some (.procedure t.text))

/-- Each actual is read from this occurrence's argument list. The two
    readers differ on borrowed inputs and immediate byte projections. -/
@[specialize] def generate (t : Token) (args : Array Expr) (expected : Option Var)
    (value : (a : Expr) → a ∈ args → Option Var → Solve Var)
    (place : (a : Expr) → a ∈ args → Solve Var) : Solve Var := do
  -- Retaining the whole problem across recursive calls copies its growing site maps.
  let {env,binder?,templates,signatures,tags,functionName,path,..} ← get
  let scope : Calls.Scope := ⟨env,binder?,templates,signatures⟩
  let ty? ← match expected with | some v => typeOf v | none => pure none
  match (scope.select ty? t).val with
  | .alternative result i =>
    let fields := (env.alternatives result)[i]!.2
    if args.size != fields.size then atSite t.toSite "S_ARITY" s!"{t.tagName} expects {fields.size} payloads"
    for _mem : a in args, f in fields do
      if let .call nested _ := a then
        if let some callee := signatures[nested.text]? then
          if (← typeOf callee.result).any env.isOutcome && !env.isOutcome f then
            atSite a.site "S_UNSUPPORTED" "outcome calls require a direct match, binding, return or propagation"
      discard <| value a _mem (some (← fresh (some f))); stored a
    return ← note t.toSite (← fresh (some result)) (some (.alternative result i))
  | .record ty =>
    let fields := env.fields ty
    if fields.size != args.size then atSite t.toSite "S_ARITY" s!"{t.text} expects {fields.size} fields"
    for _mem : a in args, (_,field) in fields do
      discard <| value a _mem (some (← fresh (some field))); stored a
    return ← note t.toSite (← fresh (some ty)) (some (.record ty))
  | .conversion ty =>
    if h : args.size = 1 then
      let a := args[0]
      have _mem : a ∈ args := Array.getElem_mem ..
      let v ← if a matches .field .. | .index .. then place a _mem else value a _mem none
      let source ← typeOf v
      if source == some .text then atSite a.site "S_UNSUPPORTED" "a host text path requires a direct text equality comparison"
      if source.any (· matches .view _) then atSite a.site "S_VIEW" "an incoming view is available only as a view call argument"
      if source.isNone then modify fun st => {st with defaults := st.defaults.push (st.path,t.toSite,v,ty)}
      unless source == some .rawWord do require (.numeric a.site v)
      return ← note t.toSite (← fresh (some ty)) (some .convert)
    else atSite t.toSite "S_ARITY" "domain conversion expects one argument"
  | .template template =>
    if args.size != template.parameterTypes.size then
      atSite t.toSite "S_ARITY" s!"{t.text} expects {template.parameterTypes.size} arguments"
    if functionName.isEmpty then
      atSite t.toSite "S_UNSUPPORTED" "numeric template call requires an enclosing checked function"
    -- Only binder actuals and a binder-valued result share this numeric cell.
    -- A fixed Bool result cannot choose the numeric specialization from context.
    let v ← fresh
    require (.numeric t.toSite v)
    for _mem : a in args, closed in template.parameterTypes do
      let formal ← Calls.slot @fresh v closed
      argument a formal .value (value a _mem (some formal)) (place a _mem)
    let request : TemplateCall := {template := t, functionName, path, site := t.toSite, «variable» := v}
    modify fun st => {st with templateCalls := st.templateCalls.push request, calls := st.calls.insert t.text}
    let result ← Calls.slot @fresh v template.resultType
    return <- note t.toSite result (some (.procedure t.text))
  | .unknown =>
    if let some op := Lanes.parse? t then
      liftM <| Lanes.validate path t op args
      let v ← fresh
      require (.fullWord t.toSite v)
      for _mem : a in args do discard <| value a _mem (some v)
      return ← note t.toSite v (some .lanes)
    if tags.contains t.tagName then
      if ty?.isNone then atSite t.toSite "S_INFERENCE" "constructor requires a closed outcome context"
      if ty?.any env.isOutcome then atSite t.toSite "S_TYPE" s!"{t.tagName} is not an alternative of the expected outcome"
    if let some (owner,_) := qualifiedSum? t then
      if env.sums.contains owner then atSite t.toSite "S_NAME" s!"unknown alternative {t.tagName}"
    atSite t.toSite "S_NAME" s!"unknown function {t.tagName}"
  | .procedure f => procedure t args f value place

end Vive.Surface.Elaboration.Calls
