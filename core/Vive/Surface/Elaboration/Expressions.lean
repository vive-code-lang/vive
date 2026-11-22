-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Solver
import Vive.Surface.Ownership.Model
import Vive.Core.ByteLayout
import Vive.Core.IR.Lanes
import Vive.Surface.Host

namespace Vive.Surface.Elaboration

def boolTy := Ty.named "Bool"

def bindOutcomeFields (tag : Token) (names : Array Token) (v : Ty) : Solve Unit := do
  let env := (← get).env
  let some (_,fields) := (env.alternatives v).find? (fun arm => arm.1 == tag.text)
    | atSite tag.toSite "S_MATCH" s!"unknown alternative {tag.text} for {v}"
  if fields.size != names.size then atSite tag.toSite "S_MATCH" s!"{tag.text} requires {fields.size} payload bindings"
  for (t,ty) in names.zip fields do
    if t.text == "_" then
      if env.isResource ty then atSite t.toSite "S_RESOURCE" "an acquired owner cannot be discarded"
    else bind t (← fresh (some ty))

private def viewArgument (s : Site) (actual required : Ty) : Solve Unit := do
  if actual != required && !(actual == .view .mutableBytes && required == .view .bytes) then
    atSite s "S_VIEW" "argument requires the declared view capability"

private partial def rootName : Expr → Option Token
  | .name t => some t
  | .field e _ | .index e _ _ => rootName e
  | _ => none

private def hostPath (e : Expr) : Solve (Option Host.Path) := do
  let q ← get
  if q.env.hosts.isEmpty then return none
  let some t := rootName e | return none
  let some loc := q.locals[t.text]? | return none
  let some ty ← typeOf loc.var | return none
  unless ty matches .host _ | .hostSlice _ do return none
  match Host.resolve q.env.hosts (fun n => if n == t.text then some ty else none) e with
  | .error message =>
    let base? := match e with | .index base _ _ | .field base _ => some base | _ => none
    if let some base := base? then
      match Host.resolve q.env.hosts (fun n => if n == t.text then some ty else none) base with
      | .ok (some path) =>
        if path.type == .text then atSite e.site "S_UNSUPPORTED" "a host text leaf must terminate a comparison operand"
      | _ => pure ()
    atSite e.site "S_TYPE" message
  | .ok p => return p

private def packedLayout (n : String) : Bool :=
  if let .ok l := Core.ByteLayout.parse n then l != .u8 else false

/-- Read only independent exact arm-root evidence. Payload names shadow outer
    locals structurally; no arm checking, speculative calls or template request. -/
private def matchArmAnchor (payloads : Std.HashMap String Ty) (arm : Expr) : Solve (Option Ty) := do
  let q ← get
  match arm with
  | .name t =>
    if let some ty := payloads[t.text]? then return some ty
    if let some loc := q.locals[t.text]? then return ← typeOf loc.var
    return none
  | .boolean .. => return some boolTy
  | .call name _ =>
    let ty := q.env.asType name.text
    if q.env.isRecord ty || (q.env.domain ty).isSome then return some ty
    if let some template := q.templates[name.text]? then return template.resultType
    if let some f := q.signatures[name.text]? then return ← typeOf f.result
    return none
  | _ => return none

/-- One cheap scan chooses one ground nominal identity before any arm is checked.
    Numeric literals and nested matches cannot manufacture that identity. -/
private def matchResultAnchor (keyword : Token) (inputTy : Ty)
    (arms : Array (Token × Array Token × Token × Expr)) : Solve Ty := do
  let alternatives := (← get).env.alternatives inputTy
  let mut chosen : Option Ty := none
  for (tag,names,_,arm) in arms do
    let some (_,fields) := alternatives.find? (fun candidate => candidate.1 == tag.text)
      | atSite tag.toSite "S_MATCH" s!"unknown alternative {tag.text} for {inputTy}"
    if fields.size != names.size then
      atSite tag.toSite "S_MATCH" s!"{tag.text} requires {fields.size} payload bindings"
    let mut payloads : Std.HashMap String Ty := {}
    for name in names, ty in fields do
      if name.text != "_" then payloads := payloads.insert name.text ty
    if let some ty ← matchArmAnchor payloads arm then
      chosen ← match chosen with
        | none => pure (some ty)
        | some prior => some <$> combine arm.site prior ty
  let some ty := chosen
    | atSite keyword.toSite "S_INFERENCE" "match result requires a known context or one exact typed arm"
  return ty

/- An expression may receive a closed outcome context. A bare tag in a new,
    unannotated binding cannot acquire one retroactively from a later use. -/
mutual
  partial def expression (e : Expr) (expected : Option Var := none) : Solve Var := do
    if let some v := expected then
      if let some ty ← typeOf v then
        if (← get).env.isOutcome ty && !(e matches .call .. | .name _ | .propagate .. | .matchValue ..) then
          atSite e.site "S_RESULT" "expected an outcome constructor, local or helper call"
    let var ← expressionCore e expected
    if let some context := expected then
      if let some target ← typeOf context then
        let env := (← get).env
        if env.isOutcome target then
          if let some actual ← typeOf var then
            unless env.isOutcome actual do atSite e.site "S_RESULT" "expected an outcome constructor, local or helper call"
      unify e.site var context
    return var

  private partial def indexValue (e : Expr) : Solve Unit := do
    unless ← physical e do
      require (.numeric e.site (← expression e)); stored e

  private partial def place (e : Expr) : Solve Var := do
    let env := (← get).env
    if let some p ← hostPath e then
      let base ← lookup p.root
      let mut last ← note p.root.toSite base.var
      let mut indexed := false
      for step in p.steps do
        let (s,ty) ← match step with
          | .field s _ _ ty => pure (s,ty)
          | .length s => pure (s,Ty.rawWord)
          | .index s pos ty => do
            if ty != .text then
              if indexed then atSite s "S_UNSUPPORTED" "host paths admit at most one indexed record"
              indexed := true
            indexValue pos
            pure (s,ty)
        last ← note s (← fresh (some ty))
      return last
    match e with
    | .name t => note e.site (← lookup t).var
    | .field root member =>
      let base ← place root
      let ty ← known root.site base "record projection requires an exact input contract; add an annotation"
      let members := env.fields ty
      if env.residents.contains ty.spelling && member.text == "value" then
        return <- note e.site (<- fresh (some .rawWord))
      if (ty matches .view .bytes | .view .mutableBytes) && !env.contextualPositions then
        atSite member.toSite "S_UNSUPPORTED" "byte value projections require the normal Source view profile"
      if member.text == "len" && (ty matches .view _) then return ← note e.site (← fresh (some .rawWord))
      if packedLayout member.text && (ty == .view .bytes || ty == .view .mutableBytes) then
        return ← note e.site base
      let some (_,field) := members.find? (fun x => x.1 == member.text) | atSite member.toSite "S_TYPE" s!"unknown field {member.text} for {ty}"
      note e.site (← fresh (some field))
    | .index root s pos =>
      let v ← place root
      let ty ← known root.site v
      indexValue pos
      match ty with
      | .view k =>
        if k != .words && !env.contextualPositions then atSite s "S_UNSUPPORTED" "byte value projections require the normal Source view profile"
        note s (← fresh (some .rawWord))
      | _ => atSite s "S_UNSUPPORTED" "indexing requires an incoming byte or word view"
    | .window root s lo hi =>
      let v ← place root
      let ty ← known root.site v
      unless ty matches .view _ do atSite s "S_VIEW" "expected incoming bytes or words"
      let bound := fun e => do
        if env.contextualPositions then
          if ← physical e then return none
        let x ← expression e
        stored e
        return some x
      let l ← bound lo; let h ← bound hi
      if let (some left,some right) := (l,h) then
        if (← typeOf left).isNone || (← typeOf right).isNone then unify s left right
      for (e,x) in #[(lo,l),(hi,h)] do
        if let some position := x then
          unless (← typeOf position).any (fun ty => (env.domain ty).isSome) do
            atSite e.site "S_VIEW" "window bounds require determined numeric domains"
      note s v
    | _ => expression e

  private partial def argument (arg : Expr) (formal : Var) (mode : ParamMode) : Solve Unit := do
    match ← typeOf formal with
    | some (.view k) =>
      unless arg matches .name _ | .window (.name _) .. do atSite arg.site "S_VIEW" "view arguments must name an incoming root"
      let v ← place arg
      viewArgument arg.site (← known arg.site v) (.view k)
    | some (.host n) =>
      let v ← place arg
      let .name t := arg | atSite arg.site "S_VIEW" "a host input must name its original root"
      unless (← lookup t).parameter do atSite arg.site "S_VIEW" "captured host views cannot be helper actuals"
      if (← typeOf v).isNone then atSite arg.site "S_SIGNATURE" "host helper inputs require explicit host annotations"
      specify arg.site v (.host n)
    | some ty =>
      if (← get).env.isResource ty then
        let .name _ := arg | atSite arg.site "S_RESOURCE" "an owner argument must name its binding"
        if mode == .value then atSite arg.site "S_RESOURCE" "owner inputs require an explicit access mode"
        discard <| expression arg (some formal)
      else discard <| expression arg (some formal)
      stored arg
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
      discard <| expression arg (some formal); stored arg

  private partial def callExpr (t : Token) (args : Array Expr) (expected : Option Var) : Solve Var := do
    let q ← get
    let ty? ← match expected with | some v => typeOf v | none => pure none
    if let some result := ty? then
      let alts := q.env.alternatives result
      if let some i := alts.findIdx? (fun row => row.1 == t.tagName) then
        let fields := alts[i]!.2
        if args.size != fields.size then atSite t.toSite "S_ARITY" s!"{t.text} expects {fields.size} payloads"
        for (a,f) in args.zip fields do
          if let .call nested _ := a then
            if let some callee := q.signatures[nested.text]? then
              if (← typeOf callee.result).any q.env.isOutcome && !q.env.isOutcome f then
                atSite a.site "S_UNSUPPORTED" "outcome calls require a direct match, binding, return or propagation"
          discard <| expression a (some (← fresh (some f))); stored a
        return ← note t.toSite (← fresh (some result)) (some (.alternative result i))
    let ty := q.env.asType t.text
    if q.env.isRecord ty then
      let fields := q.env.fields ty
      if fields.size != args.size then atSite t.toSite "S_ARITY" s!"{t.text} expects {fields.size} fields"
      for (a,(_,field)) in args.zip fields do
        discard <| expression a (some (← fresh (some field))); stored a
      return ← note t.toSite (← fresh (some ty)) (some (.record ty))
    if (q.env.domain ty).isSome then
      let #[a] := args | atSite t.toSite "S_ARITY" "domain conversion expects one argument"
      let v ← match a with | .field .. | .index .. => place a | _ => expression a
      let source ← typeOf v
      if source == some .text then atSite a.site "S_UNSUPPORTED" "a host text path requires a direct text equality comparison"
      if source.any (· matches .view _) then atSite a.site "S_VIEW" "an incoming view is available only as a view call argument"
      if source.isNone then modify fun st => {st with defaults := st.defaults.push (st.path,t.toSite,v,ty)}
      unless source == some .rawWord do require (.numeric a.site v)
      return ← note t.toSite (← fresh (some ty)) (some (.convert ty))
    if let some template := q.templates[t.text]? then
      if q.templateRequestCount >= 4096 then
        atSite t.toSite "S_LIMIT" "numeric template requests exceed 4096"
      if template.arity != args.size then
        atSite t.toSite "S_ARITY" s!"{t.text} expects {template.arity} arguments"
      if template.parameterTypes.size != template.arity then
        atSite t.toSite "S_UNSUPPORTED" "numeric template parameter plan is incomplete"
      if q.functionName.isEmpty then
        atSite t.toSite "S_UNSUPPORTED" "numeric template call requires an enclosing checked function"
      -- Reserve before recursively checking actuals, which may request templates.
      modify fun st => {st with templateRequestCount := st.templateRequestCount+1}
      -- Only binder actuals and a binder-valued result share this numeric cell.
      -- A fixed Bool result cannot choose the numeric specialization from context.
      let v ← fresh
      require (.numeric t.toSite v)
      for (a,closed) in args.zip template.parameterTypes do
        let formal ← match closed with | none => pure v | some ty => fresh (some ty)
        argument a formal .value
      let request : TemplateCall := {
        template := t
        functionName := q.functionName
        path := q.path
        site := t.toSite
        «variable» := v}
      modify fun st => {st with templateCalls := st.templateCalls.push request, calls := st.calls.insert t.text}
      let result <- match template.resultType with
        | none => pure v
        | some ty => fresh (some ty)
      return <- note t.toSite result (some (.procedure t.text))
    if let some op := Core.IR.LaneOp.parse? t.text then
      unless q.signatures.contains t.text do
        let arity := if op.unary then 2 else 3
        unless args.size == arity do atSite t.toSite "S_ARITY" s!"{t.text} expects {arity} arguments"
        let .literal _ bits := args.back! | atSite t.toSite "S_TYPE" "expected a static lane width"
        unless (Core.IR.LaneWidth.parse? (toString bits)).isSome do
          atSite t.toSite "S_TYPE" "expected a static lane width of 8, 16 or 32"
        let v ← fresh
        require (.wrapping t.toSite v)
        for a in args do discard <| expression a (some v)
        return ← note t.toSite v (some .lanes)
    let some f := q.signatures[t.text]? | do
      if q.tags.contains t.tagName then
        if ty?.isNone then atSite t.toSite "S_INFERENCE" "constructor requires a closed outcome context"
        if ty?.any q.env.isOutcome then atSite t.toSite "S_TYPE" s!"{t.tagName} is not an alternative of the expected outcome"
      atSite t.toSite "S_NAME" s!"unknown function {t.text}"
    if f.params.size != args.size then atSite t.toSite "S_ARITY" s!"{t.text} expects {f.params.size} arguments"
    let mut roots : Std.HashMap String Ty := {}
    for (a,(_,p,mode)) in args.zip f.params do
      argument a p mode
      if let some provided ← typeOf p then
        if provided matches .view _ | .host _ then
          let token? := match a with | .name n | .window (.name n) .. => some n | _ => none
          if let some n := token? then
            if let some previous := roots[n.text]? then
              unless provided == .view .bytes && previous == .view .bytes do
                atSite t.toSite "S_VIEW" "exclusive or word-span arguments require distinct incoming roots"
            roots := roots.insert n.text provided
    modify fun st => {st with calls := st.calls.insert t.text}
    note t.toSite f.result (some (.procedure t.text))

  private partial def expressionCore (e : Expr) (expected : Option Var) : Solve Var := do
    match e with
    | .literal s _ => match expected with | some v => note s v | none => note s (← fresh)
    | .boolean s _ => note s (← fresh (some boolTy))
    | .name t =>
      let v := (← lookup t).var
      if (← typeOf v).any (· matches .view _ | .host _ | .hostSlice _) then atSite t.toSite "S_VIEW" "a view is available only as a view argument or field path"
      note t.toSite v
    | .unary t a =>
      let v ← expression a
      if t.text == "!" then specify t.toSite v boolTy
      else if !(a matches .literal ..) then require (.signed t.toSite v)
      else require (.numeric t.toSite v)
      note t.toSite v
    | .binary t a b =>
      if t.text == "&&" || t.text == "||" then
        let boolean ← fresh (some boolTy)
        discard <| expression a (some boolean); discard <| expression b (some boolean)
        return ← note t.toSite boolean
      if t.text == "==" || t.text == "!=" then
        let one ← hostPath a; let two ← hostPath b
        if one.any (·.type == .text) || two.any (·.type == .text) then
          unless one.any (·.type == .text) && two.any (·.type == .text) do
            atSite t.toSite "S_TYPE" "host text comparison requires two direct text paths"
          discard <| place a; discard <| place b
          return ← note t.toSite (← fresh (some boolTy))
      let x ← expression a
      if t.text == "<<" || t.text == ">>" then
        require (.numeric a.site x)
        unless ← physical b (overflow := "S_UNSUPPORTED") do require (.numeric b.site (← expression b))
        return ← note t.toSite x
      let y ← expression b
      unify t.toSite x y
      if t.text == "==" || t.text == "!=" then
        if (← typeOf x) != some .text then require (.scalar t.toSite x)
        return ← note t.toSite (← fresh (some boolTy))
      require (.numeric t.toSite x)
      if ["<",">","<=",">="].contains t.text then return ← note t.toSite (← fresh (some boolTy))
      if ["+%","-%","*%"].contains t.text then require (.wrapping t.toSite x)
      note t.toSite x
    | .call t args => callExpr t args expected
    | .field .. | .index .. =>
      let v ← place e
      let ty ← known e.site v
      if ty == .rawWord then
        if let .field root field := e then
          if field.text == "len" then
            if let some (v,_) := (← get).exprs[root.site.key]? then
              if (← typeOf v).any (· matches .view _) then atSite e.site "S_VIEW" "view lengths require an immediate explicit domain conversion"
        atSite e.site "S_UNSUPPORTED" "word projections require an immediate explicit domain conversion"
      if ty matches .host _ | .hostSlice _ | .view _ | .text then atSite e.site "S_UNSUPPORTED" "host/view descriptors are not ordinary Source values"
      return v
    | .matchValue keyword value arms =>
      let q ← get
      let restricted : Ty → Bool
        | .view _ | .host _ | .hostSlice _ | .text => true
        | _ => false
      -- Resource graphs receive mandatory checked whole-helper certification in
      -- Ownership.checkUnits. Mapping-only environments have no such authority.
      let unvalidatedMappings := q.env.resources.isEmpty &&
        (!q.env.ownerTypes.isEmpty || !q.env.privateCarriers.isEmpty)
      if unvalidatedMappings || !q.env.hosts.isEmpty || q.task || q.env.signatures.toList.any (fun (_,f) =>
            f.effects.contains "spawn" || restricted f.result || f.params.any (fun p => restricted p.2)) then
        atSite keyword.toSite "S_UNSUPPORTED" "scalar match values require ordinary or validated resource contexts without host, view or task authority"
      -- Payload fields remain scalar/record; only the result may be tagged.
      let copyable := Ownership.copyableMatchField q.env
      let inputType : Solve Ty := do
        let input ← expression value
        let inputTy ← known value.site input "match requires an exact outcome contract"
        let alternatives := q.env.alternatives inputTy
        unless q.env.isOutcome inputTy && !alternatives.isEmpty &&
            alternatives.all (fun arm => arm.2.all copyable) do
          atSite value.site "S_UNSUPPORTED" "match values require an outcome with scalar or closed copyable record payloads"
        return inputTy
      let context ← match expected with | some result => typeOf result | none => pure none
      let (result,inputTy) ← if let (some result,some resultTy) := (expected,context) then do
          -- Preserve the known-context fast path, including its diagnostic order.
          unless Ownership.copyableMatchResult q.env resultTy do
            atSite keyword.toSite "S_UNSUPPORTED" "match value results require a closed copyable word value in an ordinary graph"
          pure (result,← inputType)
        else do
          let inputTy ← inputType
          let resultTy ← matchResultAnchor keyword inputTy arms
          unless Ownership.copyableMatchResult q.env resultTy do
            atSite keyword.toSite "S_UNSUPPORTED" "match value results require a closed copyable word value in an ordinary graph"
          let result ← match expected with
            | some cell => specify keyword.toSite cell resultTy; pure cell
            | none => fresh (some resultTy)
          pure (result,inputTy)
      let alternatives := q.env.alternatives inputTy
      let mut seen : Std.HashSet String := {}
      for (tag,names,_,arm) in arms do
        if seen.contains tag.text then atSite tag.toSite "S_MATCH" "duplicate outcome match arm"
        seen := seen.insert tag.text
        nested do
          bindOutcomeFields tag names inputTy
          discard <| expression arm (some result)
          stored arm
      let missing := alternatives.filter (!seen.contains ·.1)
      unless missing.isEmpty do
        atSite keyword.toSite "S_MATCH" ("missing outcome arms: " ++ String.intercalate ", " (missing.toList.map (·.1)))
      note keyword.toSite result
    | .window _ s .. => atSite s "S_VIEW" "windows are call-local view arguments"
    | .propagate t a =>
      if (← get).rhs != some e.site.key then modify fun q => {q with propagation := q.propagation <|> some t.toSite}
      let .result _ err := (← get).result | atSite t.toSite "S_RESULT" "propagation requires an enclosing Result return contract"
      if a matches .spawn .. | .awaitTask .. then atSite a.site "S_RESULT" "propagation requires an outcome constructor, local or helper call"
      let v ← expression a
      let .result ok inner ← known a.site v "propagation needs a determined Result operand" | atSite a.site "S_RESULT" "propagation requires a Result operand"
      if inner != err then atSite t.toSite "S_TYPE" "propagated error contracts must match exactly"
      note t.toSite (← fresh (some ok))
    | .spawn t _ | .awaitTask t _ => atSite t.toSite "S_SCOPE" "spawn/await require the selected complete task-scope shape"
end

/-- A capture can retain an already-borrowed host path until its function returns. -/
def hostCapture (e : Expr) : Solve Var := do
  let some p ← hostPath e | atSite e.site "S_UNSUPPORTED" "host captures require an incoming record or slice field"
  if p.steps.isEmpty || !(← lookup p.root).parameter then atSite e.site "S_UNSUPPORTED" "host captures require an incoming field chain"
  unless p.type matches .host _ | .hostSlice _ do atSite e.site "S_UNSUPPORTED" "host captures require record or slice field leaves"
  place e

end Vive.Surface.Elaboration
