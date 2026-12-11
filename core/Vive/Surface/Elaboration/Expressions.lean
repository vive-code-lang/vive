-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.IntegerOp
import Vive.Surface.Elaboration.Application
import Vive.Surface.Ownership.Shape
import Vive.Core.ByteLayout
import Vive.Surface.Host.Path
import Vive.Surface.Host.Indices
import Vive.Surface.Types.Cases

namespace Vive.Surface.Elaboration

def boolTy := Ty.named "Bool"

def bindOutcomeFields (tag : Token) (names : Array Token) (v : Ty) : Solve Unit := do
  let env := (← get).env
  let some (_,fields) := (env.matchCases v).find? (fun arm => arm.1 == tag.text)
    | atSite tag.toSite "S_MATCH" s!"unknown alternative {tag.text} for {v}"
  if fields.size != names.size then atSite tag.toSite "S_MATCH" s!"{tag.text} requires {fields.size} payload bindings"
  for (t,ty) in names.zip fields do
    if t.text == "_" then
      if env.isResource ty then atSite t.toSite "S_RESOURCE" "an acquired owner cannot be discarded"
    else bind t (← fresh (some ty))

private def rootName : Expr → Option Token
  | .name t => some t
  | .field e _ | .index e _ _ => rootName e
  | _ => none

/-- The owner of a bound is a type only if no lexical value shadows it. -/
def endpointType? (q : Problem) (root : Expr) (selector : Token) : Option Ty := do
  let (name,label) ← endpointHead? root selector
  guard (!q.locals.contains name.text)
  let ty ← match selector.role with
    | .endpoint key => some (q.env.asType key)
    | _ => if label.isNone then some (q.env.asType name.text) else none
  guard ((q.env.domain ty).isSome)
  return ty

def hostPath (e : Expr) : Solve (Option {p : Host.Path // Host.SmallerIndices e p}) := do
  let q ← get
  if q.env.hosts.isEmpty then return none
  let some t := rootName e | return none
  let some loc := q.locals[t.text]? | return none
  let some ty ← typeOf loc.var | return none
  unless ty matches .host _ | .hostSlice _ do return none
  match found : Host.resolve q.env.hosts (fun n => if n == t.text then some ty else none) e with
  | .error message =>
    let base? := match e with | .index base _ _ | .field base _ => some base | _ => none
    if let some base := base? then
      match Host.resolve q.env.hosts (fun n => if n == t.text then some ty else none) base with
      | .ok (some path) =>
        if path.type == .text then atSite e.site "S_UNSUPPORTED" "a host text leaf must terminate a comparison operand"
      | _ => pure ()
    atSite e.site "S_TYPE" message
  | .ok none => return none
  | .ok (some p) => return some ⟨p, Host.resolveWith_smaller found⟩

private def packedLayout (n : String) : Bool :=
  if let .ok l := Core.ByteLayout.parse n then l != .u8 else false

/-- Read only independent exact arm-root evidence. Payload names shadow outer
    locals structurally; no arm checking, speculative calls or template request. -/
def matchArmAnchor (payloads : Std.HashMap String Ty) (arm : Expr) : Solve (Option Ty) := do
  let q ← get
  match arm with
  | .name t =>
    if let some ty := payloads[t.text]? then return some ty
    if let some loc := q.locals[t.text]? then return ← typeOf loc.var
    return none
  | .awaitTask _ (.name t) =>
    if !payloads.contains t.text then
      if let some loc := q.locals[t.text]? then
        if loc.observation then return ← typeOf loc.var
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
def matchResultAnchor (keyword : Token) (inputTy : Ty)
    (arms : Array (Token × Array Token × Token × Expr)) : Solve (Option Ty) := do
  let alternatives := (← get).env.matchCases inputTy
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
  if chosen.isNone && (conditionType? keyword).isNone then
    atSite keyword.toSite "S_INFERENCE" "match result requires a known context or one exact typed arm"
  return chosen

/-- A raw read takes its domain from numeric constraints. The conversion
    belongs to this site even when a later use determines its type. -/
def projected (e : Expr) (expected : Option Var) (v : Var) : Solve Var := do
  let ty ← known e.site v
  if ty == .rawWord then
    let dest ← match expected with | some i => pure i | none => fresh
    require (.numeric e.site dest)
    return ← note e.site dest (some .convert)
  if ty matches .host _ | .hostSlice _ | .view _ | .text then atSite e.site "S_UNSUPPORTED" "host/view descriptors are not ordinary Source values"
  return v

@[inline] def indexValue (e : Expr) (value : Solve Var) : Solve Unit := do
  unless ← physical e do
    require (.numeric e.site (← value)); stored e

@[inline] def windowBound (env : TypeEnv) (e : Expr) (value : Solve Var) : Solve (Option Var) := do
  if env.contextualPositions then
    if ← physical e then return none
  let x ← value
  stored e
  return some x

-- A field or index is checked as a place before obtaining its value.
-- For other expressions, place lookup can fall back to value inference.
private def placePhase : Expr → Nat
  | .field .. | .index .. => 0
  | _ => 4

/- An expression may receive a closed outcome context. A bare tag in a new,
    unannotated binding cannot acquire one retroactively from a later use. -/
mutual
  def expression (e : Expr) (expected : Option Var := none) : Solve Var := do
    if let some v := expected then
      if let some ty ← typeOf v then
        if (← get).env.isOutcome ty && !(e matches .call .. | .name _ | .field .. | .propagate .. | .matchValue ..) &&
            !((← get).task && (e matches .awaitTask ..)) then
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
  termination_by (sizeOf e, 3)

  def place (e : Expr) : Solve Var := do
    let env := (← get).env
    if let some ⟨p, _sm⟩ ← hostPath e then
      let base ← lookup p.root
      let mut last ← note p.root.toSite base.var
      for _mem : step in p.steps do
        let (s,ty) ← match step with
          | .field s _ _ ty => pure (s,ty)
          | .length s => pure (s,Ty.rawWord)
          | .index s pos ty => do
            indexValue pos (expression pos)
            pure (s,ty)
        last ← note s (← fresh (some ty))
      return last
    plainPlace env e
  termination_by (sizeOf e, placePhase e + 1)
  decreasing_by
    all_goals simp_wf <;> try omega
    exact Prod.Lex.left _ _ (_sm _ _ _ _mem)

  def plainPlace (env : TypeEnv) (e : Expr) : Solve Var := do
    match _shape : e with
    | .name t => note e.site (← lookup t).var
    | .field root member =>
      -- An explicit numeric conversion reads the original typed operand.
      if let some ty := endpointType? (← get) root member then
        let v ← note root.site (← fresh (some ty))
        return ← note e.site v
      let base ← place root
      let ty ← known root.site base "record projection requires an exact input contract; add an annotation"
      let members := env.fields ty
      if let some role := env.residents[ty.spelling]? then
        if member.text == "value" then
          unless role.kind == .word do
            atSite member.toSite "S_RESOURCE" "anchored residents have no value projection"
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
      indexValue pos (expression pos)
      match ty with
      | .view k =>
        if k != .words && !env.contextualPositions then atSite s "S_UNSUPPORTED" "byte value projections require the normal Source view profile"
        note s (← fresh (some .rawWord))
      | _ => atSite s "S_UNSUPPORTED" "indexing requires an incoming byte or word view"
    | .window root s lo hi =>
      let v ← place root
      let ty ← known root.site v
      unless ty matches .view _ do atSite s "S_VIEW" "expected incoming bytes or words"
      let l ← windowBound env lo (expression lo); let h ← windowBound env hi (expression hi)
      if let (some left,some right) := (l,h) then
        if (← typeOf left).isNone || (← typeOf right).isNone then unify s left right
      for (e,x) in #[(lo,l),(hi,h)] do
        if let some position := x then
          unless (← typeOf position).any (fun ty => (env.domain ty).isSome) do
            atSite e.site "S_VIEW" "window bounds require determined numeric domains"
      note s v
    | .literal .. | .boolean .. | .unary .. | .binary .. | .call .. | .matchValue ..
    | .propagate .. | .spawn .. | .awaitTask .. => expression e
  termination_by (sizeOf e, placePhase e)
  decreasing_by
    all_goals simp_wf <;> try omega
    all_goals subst e; simp [placePhase]; decreasing_tactic

  def binaryExpr (t : Token) (a b : Expr) : Solve Var := do
    if t.text == "&&" || t.text == "||" then
      let boolean ← fresh (some boolTy)
      discard <| expression a (some boolean)
      let pending := (← get).pending
      discard <| expression b (some boolean)
      samePending b.site pending
      return ← note t.toSite boolean
    if t.text == "==" || t.text == "!=" then
      let one ← hostPath a; let two ← hostPath b
      if one.any (·.val.type == .text) || two.any (·.val.type == .text) then
        unless one.any (·.val.type == .text) && two.any (·.val.type == .text) do
          atSite t.toSite "S_TYPE" "host text comparison requires two direct text paths"
        discard <| place a; discard <| place b
        return ← note t.toSite (← fresh (some boolTy))
    let x ← expression a
    if let some op := IntegerOp.shift? t.text then
      require (if op.wraps then .wrapping a.site x else .numeric a.site x)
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
  termination_by (sizeOf (Expr.binary t a b), 0)

  def matchExpr (keyword : Token) (value : Expr) (arms : Array (Token × Array Token × Token × Expr))
      (expected : Option Var) : Solve Var := do
    let q ← get
    -- Payload fields remain scalar/record; only the result may be tagged.
    let copyable := Ownership.copyableMatchField q.env
    let inputType : Solve Ty := do
      let target ← match conditionType? keyword with | some ty => some <$> fresh (some ty) | none => pure none
      let input ← expression value target
      let inputTy ← known value.site input "match requires an exact outcome contract"
      let alternatives := q.env.matchCases inputTy
      unless !alternatives.isEmpty &&
          alternatives.all (fun arm => arm.2.all copyable) do
        atSite value.site "S_UNSUPPORTED" "match values require an outcome with copyable payloads"
      return inputTy
    let context ← match expected with | some result => typeOf result | none => pure none
    let (result,inputTy) ← if let (some result,some resultTy) := (expected,context) then do
        -- Preserve the known-context fast path, including its diagnostic order.
        unless Ownership.copyableMatchResult q.env resultTy do
          atSite keyword.toSite "S_UNSUPPORTED" "match value results require a closed copyable word value"
        pure (result,← inputType)
      else do
        let inputTy ← inputType
        let anchor ← matchResultAnchor keyword inputTy arms
        let result ← match expected with | some cell => pure cell | none => fresh anchor
        if let some ty := anchor then
          unless Ownership.copyableMatchResult q.env ty do
            atSite keyword.toSite "S_UNSUPPORTED" "match value results require a closed copyable word value"
          if expected.isSome then specify keyword.toSite result ty
        else
          -- A conditional binds no payload names. Both scalar arms can
          -- share a cell whose type comes from the surrounding expression.
          require (.scalar keyword.toSite result)
        pure (result,inputTy)
    let alternatives := q.env.matchCases inputTy
    let mut seen : Std.HashSet String := {}
    for (tag,_,_,_) in arms do
      if seen.contains tag.text then atSite tag.toSite "S_MATCH" "duplicate outcome match arm"
      seen := seen.insert tag.text
    discard <| branches keyword.toSite arms.attach fun ⟨(tag,names,_,arm), _mem⟩ => do
      bindOutcomeFields tag names inputTy
      discard <| expression arm (some result)
      stored arm
      return false
    let missing := alternatives.filter (!seen.contains ·.1)
    unless missing.isEmpty do
      atSite keyword.toSite "S_MATCH" ("missing outcome arms: " ++ String.intercalate ", " (missing.toList.map (·.1)))
    note keyword.toSite result
  termination_by (sizeOf (Expr.matchValue keyword value arms), 0)
  decreasing_by
    all_goals simp_wf <;> try omega
    have bound := Array.sizeOf_lt_of_mem _mem
    simp at bound
    apply Prod.Lex.left
    omega

  def expressionCore (e : Expr) (expected : Option Var) : Solve Var := do
    match e with
    | .literal t _ => match expected with | some v => note t.toSite v | none => note t.toSite (← fresh)
    | .boolean s _ => note s (← fresh (some boolTy))
    | .name t =>
      let v := (← lookup t).var
      if (← typeOf v).any (· matches .view _ | .host _ | .hostSlice _) then atSite t.toSite "S_VIEW" "a view is available only as a view argument or field path"
      note t.toSite v
    | .unary t a =>
      let v ← expression a
      if t.text == "!" then specify t.toSite v boolTy
      else if t.text == "-" && !(a matches .literal ..) then require (.signed t.toSite v)
      else require (.numeric t.toSite v)
      note t.toSite v
    | .binary t a b => binaryExpr t a b
    | .call t args =>
      Calls.generate t args expected (fun a _mem context => expression a context) (fun a _mem => place a)
    | .field root member =>
      match endpointType? (← get) root member with
      | some ty =>
        discard <| note root.site (← fresh (some ty))
        let v ← match expected with | some v => pure v | none => fresh
        modify fun q => {q with defaults := q.defaults.push (q.path,e.site,v,ty)}
        require (.numeric e.site v)
        note e.site v
      | none => projected e expected (← place (.field root member))
    | .index root s pos => projected e expected (← place (.index root s pos))
    | .matchValue keyword value arms => matchExpr keyword value arms expected
    | .window _ s .. => atSite s "S_VIEW" "windows are call-local view arguments"
    | .propagate t a =>
      let .result _ err := (← get).result | atSite t.toSite "S_RESULT" "propagation requires an enclosing Result return contract"
      if a matches .spawn .. then
        if (← get).task then atSite a.site "S_SCOPE" "spawn must be in the launch prefix of its scope"
        atSite a.site "S_RESULT" "propagation requires an outcome constructor, local or helper call"
      let v ← expression a
      settled t.toSite
      let .result ok inner ← known a.site v "propagation needs a determined Result operand" | atSite a.site "S_RESULT" "propagation requires a Result operand"
      if inner != err then atSite t.toSite "S_TYPE" "propagated error contracts must match exactly"
      note t.toSite (← fresh (some ok))
    | .awaitTask t (.name obs) => note t.toSite (← awaitObservation obs)
    | .awaitTask t _ => atSite t.toSite "S_SCOPE" "await must name a live observation"
    | .spawn t _ => atSite t.toSite "S_SCOPE" "spawn requires a fallible binding in its enclosing scope"
  termination_by (sizeOf e, 2)
  decreasing_by
    all_goals simp_wf <;> try omega
    all_goals first
      | have lt := Array.sizeOf_lt_of_mem _mem; apply Prod.Lex.left; omega
      | simp [placePhase]; decreasing_tactic
end

/-- A capture can retain an already-borrowed host path until its function returns. -/
def hostCapture (e : Expr) : Solve Var := do
  let some ⟨p, _⟩ ← hostPath e | atSite e.site "S_UNSUPPORTED" "host captures require an incoming record or slice field"
  if p.steps.isEmpty || !(← lookup p.root).parameter then atSite e.site "S_UNSUPPORTED" "host captures require an incoming field chain"
  unless p.type matches .host _ | .hostSlice _ do atSite e.site "S_UNSUPPORTED" "host captures require record or slice field leaves"
  place e

end Vive.Surface.Elaboration
