-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Expressions
import Vive.Surface.Concurrency.Admission
import Vive.Surface.Concurrency.Tail

namespace Vive.Surface.Elaboration

def annotated (t : Token) : Solve Ty := do
  let env := (← get).env
  let n := t.text
  let ty := env.annotation n
  if (← get).binder? == some ty then return ty
  match ty with
  | .named k => unless env.known k do atSite t.toSite "S_TYPE" s!"unknown type {k}"
  | .result (.named a) (.named b) => unless env.known a && env.known b do atSite t.toSite "S_TYPE" s!"unknown Result payload of {n}"
  | _ => pure ()
  return ty

def expected? (t : Option Token) : Solve (Option Var) := do
  match t with | none => return none | some name => return some (← fresh (some (← annotated name)))

def outcome (e : Expr) : Solve Ty := do
  let v ← expression e
  let ty ← known e.site v "match requires an exact outcome contract"
  unless (← get).env.isOutcome ty do atSite e.site "S_MATCH" "match requires a Result local or helper call"
  return ty

/-- Type a statement and its nested blocks. A true result means every
    continuing path transfers control, including a loop break. -/
@[specialize] def statement (st : Stmt) (capturePrefix : Bool)
    (block : (xs : Array Stmt) → sizeOf xs < sizeOf st → Solve Bool) : Solve Bool := do
  match st with
  | .ret site none => settled site; return true
  | .ret _ (some e) =>
    if let .call callee _ := e then
      let q ← get
      if !q.env.isOutcome q.result then
        if let some f := q.signatures[callee.text]? then
          if (← typeOf f.result).any q.env.isOutcome then
            atSite e.site "S_UNSUPPORTED" "outcome calls require matching, propagation or an outcome return"
    discard <| expression e (some (← fresh (some (← get).result))); stored e
    settled st.site
    return true
  | .bind name annotation e =>
    let context ← expected? annotation
    let v ← expression e context
    require (.bindable name.toSite v)
    bind name v; stored e
  | .usingOwner _ name e =>
    let v ← expression e
    let .result owner _ ← known e.site v | atSite e.site "S_SCOPE" "failure scope requires a direct owner acquisition"
    unless (← get).env.isResource owner do
      atSite e.site "S_SCOPE" "failure scope requires a synchronous owner acquisition"
    -- Each acquired owner encloses the remaining statements in its success arm.
    modify fun q => {q with scope := {}}
    bind name (← fresh (some owner))
  | .assign name e =>
    let l ← lookup name
    if l.countIndex then atSite name.toSite "S_CONTROL" "count iteration indices cannot be assigned"
    let prior ← typeOf l.var
    if prior.any (· matches .view _ | .host _ | .hostSlice _) then atSite name.toSite "S_VIEW" "incoming and captured views cannot be reassigned"
    let wasUnknown := prior.isNone
    let rhs ← expression e (some l.var)
    if wasUnknown then
      if let some ty ← typeOf rhs then
        if (← get).env.isOutcome ty then atSite name.toSite "S_TYPE" "cannot assign a Result to a scalar binding"
        if l.parameter && (← get).env.isRecord ty then atSite name.toSite "S_INFERENCE" "replacement cannot establish the entry contract of a private record parameter"
    stored e
    require (.assignable name.toSite l.var)
  | .assignField name field e =>
    let l ← lookup name
    let ty ← known name.toSite l.var "field replacement requires an exact record input contract"
    if ty matches .host _ | .hostSlice _ then atSite field.toSite "S_UNSUPPORTED" "host field mutation is outside Surface"
    let some (_,fty) := ((← get).env.fields ty).find? (fun pair => pair.1 == field.text)
      | atSite field.toSite "S_TYPE" s!"unknown record field {field.text}"
    discard <| expression e (some (← fresh (some fty))); stored e
  | .store name i e =>
    let l ← lookup name
    unless (← known name.toSite l.var) == .view .mutableBytes do atSite name.toSite "S_VIEW" "byte store requires an edit root"
    unless ← physical i do require (.numeric i.site (← expression i)); stored i
    unless ← physical e 255 do require (.numeric e.site (← expression e)); stored e
  | .unpack t names e =>
    let v ← expression e
    let ty ← known e.site v "record bindings require an exact RHS record contract"
    let env := (← get).env
    unless env.isRecord ty do atSite t.toSite "S_TYPE" "record bindings require a copyable record value"
    let fields := env.fields ty
    if fields.size != names.size then atSite t.toSite "S_ARITY" s!"{ty} requires {fields.size} bindings"
    for (name,(_,f)) in names.zip fields do
      if name.text != "_" then bind name (← fresh (some f))
  | .branch c yes no =>
    discard <| expression c (some (← fresh (some boolTy)))
    return ← branches c.site #[yes,no].attach fun ⟨body, h⟩ =>
      block body (by simp at h; rcases h with rfl | rfl <;> simp <;> omega)
  | .loop c body =>
    let pending := (← get).pending
    modify fun q => {q with inside := q.inside+1}
    discard <| expression c (some (← fresh (some boolTy)))
    discard <| nested <| block body (by simp; omega)
    modify fun q => {q with inside := q.inside-1, pending}
  | .count t endpoint body =>
    if let .name n := endpoint then
      if (← typeOf (← lookup n).var).any (· matches .host _ | .hostSlice _) then
        atSite endpoint.site "S_TYPE" "count iteration requires a zero-based numeric domain"
    let v ← expression endpoint
    require (.count t.toSite v); stored endpoint
    let pending := (← get).pending
    modify fun q => {q with inside := q.inside+1}
    discard <| nested do bind t v true; block body (by simp; omega)
    modify fun q => {q with inside := q.inside-1, pending}
  | .transfer t =>
    if (← get).inside == 0 then atSite t.toSite "S_CONTROL" s!"{t.text} outside a loop"
    if (← get).inside == (← get).taskDepth then settled t.toSite
    return true
  | .matchValue t e arms =>
    let ty ← outcome e
    let mut seen : Std.HashSet String := {}
    for (tag,_,_) in arms do
      if seen.contains tag.text then atSite tag.toSite "S_MATCH" "duplicate outcome match arm"
      seen := seen.insert tag.text
    let terminal ← branches t.toSite arms.attach fun ⟨(tag,names,body), h⟩ => do
      bindOutcomeFields tag names ty
      block body (by have lt := Array.sizeOf_lt_of_mem h; simp at lt ⊢; omega)
    let missing := ((← get).env.alternatives ty).filter (!seen.contains ·.1)
    if !missing.isEmpty then atSite t.toSite "S_MATCH" ("missing outcome arms: " ++ String.intercalate ", " (missing.toList.map (·.1)))
    return terminal
  | .patternBind tag names e otherwise =>
    let ty ← outcome e
    let env := (← get).env
    let cases := env.alternatives ty
    if env.hasResident ty then
      atSite tag.toSite "S_RESOURCE" "a borrowed resident requires a lexical match arm"
    if env.isLinear ty then
      if let some (name,_) := cases.find? (fun arm => arm.1 != tag.text && arm.2.any env.isLinear) then
        atSite tag.toSite "S_RESOURCE" s!"use match to handle the owner in '{name}'"
    if cases.size < 2 then atSite tag.toSite "S_MATCH" "refutable pattern bindings require at least two alternatives"
    let pending := (← get).pending
    unless ← nested (block otherwise (by simp; omega)) do atSite tag.toSite "S_CONTROL" "pattern binding else must return, break or continue on every path"
    modify fun q => {q with pending}
    bindOutcomeFields tag names ty
  | .capture t e =>
    unless capturePrefix do atSite t.toSite "S_UNSUPPORTED" "host captures require a leading function declaration prefix"
    bind t (← hostCapture e)
  | .taskScope group body =>
    let q ← get
    settled group.toSite
    unless Concurrency.parentResult q.env q.result do
      atSite group.toSite "S_TYPE" "task scope requires a copyable Result with a singleton-zero error domain"
    let ⟨spec, _sm⟩ ← liftM <| Concurrency.readScope q.path group body
    modify fun state => {state with task := true, taskDepth := q.inside}
    let terminal ← nested do
      for child in spec.children do
        let payload ← bindObservation child.name
        discard <| expression child.call (some payload)
      if let some front := spec.foreground then
        bind front.name (← expression front.call (← expected? front.annotation))
      let done_ ← block spec.tail (by simp; omega)
      settled group.toSite
      return done_
    modify fun state => {state with taskDepth := q.taskDepth}
    return terminal
  return false

/-- Type statements in lexical order. The capture prefix ends at
    the first ordinary statement and transfer ends the block. -/
def statements (xs : Array Stmt) (top := false) : Solve Bool := do
  let mut terminal := false
  let mut capturePrefix := top
  for _mem : st in xs do
    if terminal then atSite (((← get).heads[st.site.key]?).map (·.toSite) |>.getD st.site) "S_UNSUPPORTED" "unreachable statements are outside scalar-0"
    unless st matches .capture .. do capturePrefix := false
    terminal ← statement st capturePrefix (fun block _lt => statements block)
  return terminal
termination_by sizeOf xs
decreasing_by exact Nat.lt_trans _lt (Array.sizeOf_lt_of_mem _mem)

end Vive.Surface.Elaboration
