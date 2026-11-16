-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Expressions
import Vive.Surface.Concurrency.Scope

namespace Vive.Surface.Elaboration

def annotated (t : Token) : Solve Ty := do
  let env := (← get).env
  let n := t.text
  let ty := env.annotation n
  let allowed := fun (n : String) => n == "Bool" || env.declared n
  match ty with
  | .named k => unless allowed k do atSite t.toSite "S_TYPE" s!"unknown type {k}"
  | .result (.named a) (.named b) => unless allowed a && allowed b do atSite t.toSite "S_TYPE" s!"unknown Result payload of {n}"
  | _ => pure ()
  return ty

private def expected? (t : Option Token) : Solve (Option Var) := do
  match t with | none => return none | some name => return some (← fresh (some (← annotated name)))

private def openFields (tag : Token) (names : Array Token) (v : Ty) : Solve Unit := do
  let env := (← get).env
  let some (_,fields) := (env.alternatives v).find? (fun arm => arm.1 == tag.text)
    | atSite tag.toSite "S_MATCH" s!"unknown alternative {tag.text} for {v}"
  if fields.size != names.size then atSite tag.toSite "S_MATCH" s!"{tag.text} requires {fields.size} payload bindings"
  for (t,ty) in names.zip fields do
    if t.text == "_" then
      if env.isResource ty then atSite t.toSite "S_RESOURCE" "an acquired owner cannot be discarded"
    else bind t (← fresh (some ty))

private def outcome (e : Expr) : Solve Ty := do
  let v ← expression e
  let ty ← known e.site v "match requires an exact outcome contract"
  unless (← get).env.isOutcome ty do atSite e.site "S_MATCH" "match requires a Result local or helper call"
  return ty

/-- Type every statement in lexical order; the flag means that every path transfers
    control (including a loop break), which governs reachability and pattern fallbacks. -/
partial def statements (xs : Array Stmt) (top := false) : Solve Bool := do
  let mut terminal := false
  let mut capturePrefix := top
  for (st,i) in xs.zipIdx do
    if terminal then atSite (((← get).heads[st.site.key]?).map (·.toSite) |>.getD st.site) "S_UNSUPPORTED" "unreachable statements are outside scalar-0"
    unless st matches .capture .. do capturePrefix := false
    let rhs := match st with | .bind _ _ e | .assign _ e | .assignField _ _ e => some e.site.key | _ => none
    modify fun q => {q with rhs}
    match st with
    | .ret _ none => terminal := true
    | .ret _ (some e) =>
      if let .call callee _ := e then
        let q ← get
        if !q.env.isOutcome q.result && (q.signatures[callee.text]?).any (fun f => q.env.isOutcome f.result) then
          atSite e.site "S_UNSUPPORTED" "outcome calls require matching, propagation or an outcome return"
      discard <| expression e (some (← fresh (some (← get).result))); stored e
      terminal := true
    | .bind name annotation e =>
      let context ← expected? annotation
      let v ← expression e context
      require (.bindable name.toSite v)
      bind name v; stored e
    | .usingOwner _ name e =>
      let v ← expression e
      let .result owner _ ← known e.site v | atSite e.site "S_SCOPE" "failure scope requires a direct owner acquisition"
      -- Each acquired owner encloses the remaining statements in its success arm.
      modify fun q => {q with scope := {},markedScope := true}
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
      let y ← nested <| statements yes
      let n ← nested <| statements no
      terminal := y && n
    | .loop c body =>
      discard <| expression c (some (← fresh (some boolTy)))
      modify fun q => {q with inside := q.inside+1}
      discard <| nested <| statements body
      modify fun q => {q with inside := q.inside-1}
    | .count t endpoint body =>
      if let .name n := endpoint then
        if (← typeOf (← lookup n).var).any (· matches .host _ | .hostSlice _) then
          atSite endpoint.site "S_TYPE" "count iteration requires a zero-based numeric domain"
      let v ← expression endpoint
      require (.count t.toSite v); stored endpoint
      modify fun q => {q with inside := q.inside+1}
      discard <| nested do bind t v true; statements body
      modify fun q => {q with inside := q.inside-1}
    | .transfer t =>
      if (← get).inside == 0 then atSite t.toSite "S_CONTROL" s!"{t.text} outside a loop"
      terminal := true
    | .matchValue t e arms =>
      let ty ← outcome e
      let mut seen : Std.HashSet String := {}
      terminal := true
      for (tag,names,body) in arms do
        if seen.contains tag.text then atSite tag.toSite "S_MATCH" "duplicate outcome match arm"
        seen := seen.insert tag.text
        let term ← nested do openFields tag names ty; statements body
        terminal := terminal && term
      let missing := ((← get).env.alternatives ty).filter (!seen.contains ·.1)
      if !missing.isEmpty then atSite t.toSite "S_MATCH" ("missing outcome arms: " ++ String.intercalate ", " (missing.toList.map (·.1)))
    | .patternBind tag names e otherwise =>
      modify fun q => {q with hasPattern := true}
      let ty ← outcome e
      let env := (← get).env
      let owns := fun kind => env.isResource kind || (env.fields kind).any (env.isResource ·.2)
      if (env.alternatives ty).any (·.2.any owns) then
        atSite tag.toSite "S_RESOURCE" "scalar pattern bindings cannot discard resource alternatives"
      if (env.alternatives ty).size < 2 then atSite tag.toSite "S_MATCH" "refutable pattern bindings require at least two alternatives"
      unless ← nested (statements otherwise) do atSite tag.toSite "S_CONTROL" "pattern binding else must return, break or continue on every path"
      openFields tag names ty
    | .capture t e =>
      unless capturePrefix do atSite t.toSite "S_UNSUPPORTED" "host captures require a leading function declaration prefix"
      bind t (← hostCapture e)
    | .taskScope group body =>
      let q ← get
      if !top || i+1 != xs.size || q.task then atSite group.toSite "S_SCOPE" "one terminal, top-level task scope is supported"
      let .result ok err := q.result | atSite group.toSite "S_TYPE" "task scope requires scalar Result with a singleton-zero error domain"
      unless q.env.isScalar ok && (q.env.domain err).any (fun d => d.lower == 0 && d.upper == 0) do
        atSite group.toSite "S_TYPE" "task scope requires scalar Result with a singleton-zero error domain"
      let spec ← liftM <| Concurrency.scope q.path group body
      let child ← expression spec.child (← expected? spec.childAnnotation)
      let front ← expression spec.foreground (← expected? spec.foregroundAnnotation)
      terminal ← nested do
        bind spec.foregroundName front
        bind spec.childName child
        statements spec.tail
      unless terminal do atSite group.toSite "S_RETURN" "task scope must return after awaiting its child"
      modify fun state => {state with task := true}
  return terminal

end Vive.Surface.Elaboration
