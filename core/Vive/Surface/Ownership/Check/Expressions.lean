-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Check.Duties
import Vive.Surface.Types.Cases
import Vive.Surface.IntegerOp

/-! Check operands in source order and record the temporary owners that survive until a call. -/
namespace Vive.Surface.Ownership.Check

private def checkedArithmetic (c : Walk) (t : Token) (live : Live) : CheckM Unit := do
  if live.pending.get then problem c t.toSite pendingTrapMessage

def exprTy (c : Walk) (locals : Locals) (e : Expr) : Ty := Id.run do
  if let some item := c.checked.bind (fun f => f.exprs[e.site.key]?) then return item.type
  match e with
  | .name t => return ((localAt? c locals t).map (·.type)).getD (.named "")
  | .call t _ =>
    if let some sig := c.types.signatures[t.text]? then return sig.result
    return .named t.text
  | .propagate _ x => if let .result ok _ := exprTy c locals x then return ok else return .named ""
  | _ => return .named ""

/-- A produced owner remains the caller's duty until every operand is ready. -/
private def operandTemp? (c : Walk) (outer : Token) (index : Nat) (formal : Ty)
    (mode : ParamMode) (arg : Expr) : Option OperandTemp := do
  guard (mode == .take && (arg matches .call .. | .propagate ..))
  let checked ← c.checked
  let info ← checked.exprs[arg.site.key]?
  guard (info.type == formal)
  return {identity := (outer.toSite.key,index), source := arg.site, ty := formal, producer := info.call}

private def checkProfile (c : Walk) (t : Token) (withLive : Bool) (live : Live) (result : Ty) : CheckM Unit := do
  unless c.produces.contains t.text && !c.types.residentProducers.contains t.text do return
  let helper := withLive && c.authored.contains t.text
  if helper || live.stack.foldl (fun n d => n + c.types.ownerCount d.ty) (c.types.ownerCount result) > 1 then
    modify fun p => {p with profileViolation := p.profileViolation <|> some t.toSite}

/-- Match each iterator to the declaration identity of its actual parent.
    Shadowing and equal nominal types cannot substitute another deque. -/
private def checkResidents (c : Walk) (ls : Locals) (t : Token) (args : Array Expr)
    (sig : FunctionType) (inputs : Array ResidentInput) : CheckM Unit := do
  let mut seen := []
  for input in inputs do
    let parent := args[input.parentInput]!
    let iterator := args[input.residentInput]!
    let origin := fun (arg : Expr) => c.checked.bind fun f => f.origins[arg.site.key]?.map (·.toSite.key)
    let some binder := origin iterator
      | problem c iterator.site "resident argument must name its binding"
    let some root := c.anchors[binder]?
      | problem c iterator.site "resident operation requires an active resident iterator"
    unless origin parent == some root do
      problem c parent.site "iterator argument belongs to a different parent"
    if seen.contains binder then problem c t.toSite "iterator arguments must be distinct"
    seen := binder :: seen
    if sig.modes[input.residentInput]! == .edit &&
        c.fn.params.any (fun p => p.mode == .view && p.name.toSite.key == binder) then
      problem c iterator.site "a view resource cannot be passed for edit or take"
  if c.residents.isEmpty then return
  for mode in sig.modes, arg in args do
    if mode == .view then continue
    let .name name := arg | continue
    let some binding := localAt? c ls name | continue
    if c.residents.any (fun loan => loan.parent == binding.token.toSite.key) then
      problem c arg.site "the parent cannot be edited or taken while its resident is live"

private def formal? (sig : Option FunctionType) (payload : Array Ty) (i : Nat) :
    Option (Ty × ParamMode) := do
  match sig with
  | some proc => return ((← proc.params[i]?).2, ← proc.modes[i]?)
  | none => return (← payload[i]?, .take)

partial def eval (c : Walk) (ls : Locals) (live : Live) (e : Expr) : CheckM Live := do
  match e with
  | .name t =>
    if let some v := localAt? c ls t then
      if c.types.residents.contains v.type.spelling then
        problem c t.toSite "a resident cannot be copied or moved"
      if c.types.isLinear v.type then
        unless (live.named? v.token.toSite.key).isSome do
          problem c t.toSite "owner is unavailable or already consumed"
    return live
  | .matchValue t value arms =>
    let some checked := c.checked
      | problem c t.toSite "resource scalar matches require checked ownership metadata" "S_UNSUPPORTED"
    let some result := checked.exprs[t.toSite.key]?
      | problem c t.toSite "resource scalar match result metadata is missing" "S_UNSUPPORTED"
    let some input := checked.exprs[value.site.key]?
      | problem c value.site "resource scalar match scrutinee metadata is missing" "S_UNSUPPORTED"
    let variants := c.types.matchCases input.type
    unless copyableMatchResult c.types result.type &&
        !variants.isEmpty && variants.all (fun a => a.2.all (copyableMatchField c.types)) do
      problem c t.toSite "resource matches require a closed copyable result and scalar or validated record payloads" "S_UNSUPPORTED"
    let entry ← eval c ls live value
    unless Live.same live entry do problem c value.site "scalar match scrutinee changes owner custody"
    for (tag,names,_,arm) in arms do
      let some (_,fields) := variants.find? (·.1 == tag.text)
        | problem c tag.toSite "unknown scalar match alternative" "S_MATCH"
      unless names.size == fields.size do problem c tag.toSite "scalar match payload arity differs" "S_MATCH"
      for name in names, field in fields do
        if name.text != "_" then
          unless checked.bindings[name.toSite.key]? == some field do
            problem c name.toSite "scalar match payload metadata differs" "S_UNSUPPORTED"
      unless Live.same entry (← eval c ls entry arm) do
        problem c arm.site "scalar match arm changes owner custody"
    return entry
  | .field (.name token) field =>
    if let some binding := localAt? c ls token then
      if let some role := c.types.residents[binding.type.spelling]? then
        if field.text == "value" && role.kind != .word then
          problem c field.toSite "anchored residents have no value projection"
        let some loan := c.residents.find? (·.binder == binding.token.toSite.key)
          | problem c field.toSite "resident projection is outside its lexical arm"
        unless field.text == "value" && loan.binder == binding.token.toSite.key &&
            loan.role == binding.type.spelling && (live.named? loan.parent).isSome do
          problem c field.toSite "resident projection requires its exact live parent and binding"
        return live
      if c.types.isLinear (exprTy c ls e) then
        problem c field.toSite "unpack the owning record to transfer a field"
    eval c ls live (.name token)
  | .field a field =>
    if c.types.isLinear (exprTy c ls a) then
      problem c field.toSite "bind an owning record before projecting a field"
    eval c ls live a
  | .unary t a =>
    let after ← eval c ls live a
    if t.text == "-" && !(a matches .literal ..) then checkedArithmetic c t after
    return after
  | .awaitTask _ a => eval c ls live a
  | .index a _ b => eval c ls (← eval c ls live a) b
  | .window a _ b z => eval c ls (← eval c ls (← eval c ls live a) b) z
  | .binary t a b =>
    let before ← eval c ls live a
    let after ← eval c ls before b
    if ["&&","||"].contains t.text && !Live.same before after then
      problem c t.toSite "short-circuit paths disagree about owner custody"
    if (IntegerOp.parse? t.text).any (fun op => op matches .add | .sub | .mul | .div | .rem) then
      checkedArithmetic c t after
    return after
  | .propagate t a =>
    let mut after ← eval c ls live a
    if a matches .name _ then
      if c.types.isLinear (exprTy c ls a) then after ← takeNamed c ls after a
    propagateExit c t.toSite after
    return after
  | .call t args =>
    if c.types.residentProducers.contains t.text && c.residentAcquire != some t.toSite.key then
      problem c t.toSite "a resident producer requires a direct lexical match"
    let resolution := c.checked.bind fun f => f.exprs[e.site.key]?.bind (·.call)
    let signature := match resolution with
      | some (.procedure n) => c.types.signatures[n]?
      | none => c.types.signatures[t.text]?
      | _ => none
    let payload := match resolution with
      | some (.alternative ty ordinal) => (c.types.alternatives ty)[ordinal]!.2
      | some (.record ty) => (c.types.fields ty).map (·.2)
      | _ => #[]
    if let some (.alternative ty _) := resolution then
      if c.types.ownerTypes.contains ty.spelling then
        problem c t.toSite "only the provider may construct its opaque stored outcome" "S_VISIBILITY"
    let residents := c.types.residentInputs.getD t.text #[]
    if let some sig := signature then checkResidents c ls t args sig residents
    let mut after := live
    let mut operands := #[]
    let mut temps := #[]
    for a in args, i in [:args.size] do
      unless signature.isSome && residents.any (·.residentInput == i) do
        after ← eval c ls after a
      let some (ty,mode) := formal? signature payload i | continue
      unless c.types.isLinear ty do continue
      let temporary := operandTemp? c t i ty mode a
      if let some temp := temporary then
        let duty := {source := a.site.token temp.ty.spelling, ty := temp.ty, custody := .temporary temp.identity}
        after := .ofStack c.types (duty :: after.stack)
        if temps.isEmpty then temps := Array.replicate args.size none
        temps := temps.set! i temporary
      unless c.types.residents.contains ty.spelling do
        operands := operands.push (OwnerOperand.mk a mode temporary)
    if !temps.isEmpty then
      modify fun p => {p with operands := p.operands.insert t.toSite.key temps}
    if let some sig := signature then
      if after.pending.get && !c.terminals.contains t.text then
        problem c t.toSite "only the checked terminal may be called while this duty is pending"
      let withLive := !after.stack.isEmpty
      let target := do
        let _ ← c.refusal
        let .procedure name ← resolution | none
        let #[(formal,_)] := sig.params | none
        return (t,name,formal)
      if !operands.isEmpty then after ← transfer c ls after operands target
      if c.selected then checkProfile c t withLive after sig.result
    else if (resolution matches some .convert) || (resolution.isNone && c.types.converts t) then
      checkedArithmetic c t after
    else if !operands.isEmpty then
      after ← transfer c ls after operands
    else if resolution.isNone && c.types.records.contains t.text && c.types.isLinear (.named t.text) then
      if let some a := args[0]? then after ← takeNamed c ls after a
    return after
  | .spawn t _ =>
    unless live.stack.isEmpty do problem c t.toSite "scalar task scope cannot retain a live owner"
    return live
  | _ => return live

end Vive.Surface.Ownership.Check
