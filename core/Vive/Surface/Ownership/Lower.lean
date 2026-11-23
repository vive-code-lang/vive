-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Carriers
import Vive.Surface.Lowering.Calls
import Vive.Surface.Provider.Emit

namespace Vive.Surface.Ownership
open Lowering

private def vacant (ty : String) := localSlot ("?:" ++ ty)

private def operand (n : String) (ty : Ty) : Emit Value := do
  let env := (← read).types
  return {operand := n,kind := if (coreType? env ty).isSome then .place else kindOf env ty}

private def guardPayload (s : Site) (ty : Ty) (vals : Array String) : Emit Unit := do
  if (coreType? (← read).types ty).isNone then Aggregate.guardValue guardScalar s ty vals

private def removeDuty (place : String) : Emit Unit := do
  let b ← get
  if let (home,parent) :: rest := b.ownerParent then
    if home == place then
      set {b with ownerFailure := parent, ownerParent := rest, ownerScopes := b.ownerScopes.filter (·.1 != place)}

private def callFrame (s : Site) (p : Provider.CallPlan) (values : Array String)
    (yes no : String) : Emit (Array String) := do
  -- Anchored operations reuse the active resident's adapter verbatim; a fresh
  -- reference would disconnect the iterator from its issuing resident.
  let anchored := p.anchored.isSome
  let copied := p.anchored.bind (·.copiedWord)
  let mut homes := #[]
  let mut wordViews : Array (Prod String String) := #[]
  for (f,i) in p.formals.zipIdx do
    if let some pos := p.inputs.toList.idxOf? i then
      let src := values[pos]!
      if p.ownerViews.contains i && !anchored then
        let child <- vacant f.ty.spelling
        emit s ["ref.local",child,src]
        homes := homes.push child
      else if p.wordViews.contains i then
        unless f.ty == .ref .word && f.entry && f.ok && f.err && !Provider.hasLoan f do
          problem s "S_LIBRARY" "invalid checked scalar word reference adapter"
        let home <- slot
        moveTo s home src
        let child <- vacant f.ty.spelling
        emit s ["ref.local",child,home]
        homes := homes.push child
        wordViews := wordViews.push (child,home)
      -- A val header is not a verified read-only Core effect summary.
      else if f.ty == .word then
        let dst ← slot
        moveTo s dst src
        homes := homes.push dst
      else homes := homes.push src
    else if p.resident.any (fun r => r.output == i) then
      -- An anchored resident position names its exact issuing parent view;
      -- word residents stay plain ref<word> slots.
      let r := p.resident.get!
      if (← read).types.residents[r.role]?.any (·.kind == .anchored) && r.reference < homes.size then
        homes := homes.push (← vacant (f.ty.spelling ++ "@" ++ homes[r.reference]!))
      else homes := homes.push (← vacant f.ty.spelling)
    else homes := homes.push (← vacant f.ty.spelling)
  if wordViews.isEmpty && copied.isNone then
    emitInvocation s p.callee homes.toList (.branch yes no)
  else
    let accepted <- fresh
    let refused <- fresh
    emitInvocation s p.callee homes.toList (.branch accepted refused)
    -- The result borrows only the ordinary parent, never this key snapshot.
    -- Close the scalar reference before either Source arm or its guards run.
    let snapshot ← if copied.isSome then slot else pure ""
    for (label,next,success) in [(accepted,yes,true),(refused,no,false)] do
      mark s label
      for (child,home) in wordViews.reverse do
        emit s ["drop",child]
        emit s ["drop",home]
      if success then
        if let some itemAt := copied then
          -- Materialize the scalar item before any Source continuation; the
          -- element output closes here and stays untouched on refusal.
          let home := homes[itemAt]!
          if p.formals[itemAt]?.any (·.ty == .ref .word) then
            emit s ["ref.word",snapshot,home]
          else
            moveTo s snapshot home
          emit s ["drop",home]
      jump s next
    if let some itemAt := copied then return homes.set! itemAt snapshot
  return homes

/-- Supply a raw finalizer on exactly one physical edge. A refused finalizer
    still consumed the input, so either edge can continue with its parent. -/
private def terminal (s : Site) (ty : Ty) (place yes no : String) : Emit Unit := do
  let c ← read
  let .named name := ty | problem s "S_RESOURCE" "expected a named resource for finalization"
  let some (some target) := c.types.resources[name]? | problem s "S_RESOURCE" "a pending duty has no implicit terminal"
  if let some p := c.providers[target]? then
    discard <| callFrame s p #[place] yes no
    return
  if let some l := c.links[target]? then
    let mut actual := #[]
    for f in l.frame.formals do
      actual := actual.push (← if f.live then pure place else vacant (f.type.getD "word"))
    emitInvocation s l.name actual.toList (.branch yes no)
    return
  problem s "S_CALL" s!"missing checked terminal '{target}'"

private def destruct (s : Site) (ty : Ty) (place : String) :
    Emit (Array (String × Array (Ty × Array String) × String)) := do
  let env := (← read).types
  let mut cmd := ["match",place]
  let mut result := #[]
  for ((tag,types),k) in (env.alternatives ty).zipIdx do
    let label ← fresh
    let mut fields := #[]
    if k != 0 then cmd := cmd ++ ["|"]
    cmd := cmd ++ [tag]
    for field in types do
      let homes ← (carriers env field).mapM vacant
      fields := fields.push (field,homes)
      cmd := cmd ++ homes.toList
    cmd := cmd ++ ["->",label]
    result := result.push (tag,fields,label)
  emit s cmd
  return result

private partial def clean (s : Site) (ty : Ty) (place outer : String) : Emit Unit := do
  let env := (← read).types
  if env.isResource ty then
    let next ← fresh; let no ← fresh
    terminal s ty place next no
    mark s next; jump s outer; mark s no; jump s outer
  else
    let dispose := fun (fields : Array (Ty × Array String)) => do
      let owners := fields.reverse.filter (fun f => (coreType? env f.1).isSome)
      if owners.isEmpty then jump s outer
      for ((t,homes),i) in owners.zipIdx do
        let next ← if i+1 == owners.size then pure outer else fresh
        clean s t homes[0]! next
        if next != outer then mark s next
    if env.isRecord ty then
      let fields ← (env.fields ty).mapM fun (_,t) => do
        return (t,← (carriers env t).mapM vacant)
      emit s (["unpack",place] ++ (fields.flatMap (·.2)).toList)
      dispose fields
    else
      for (_,fields,label) in ← destruct s ty place do
        mark s label
        dispose fields

private def track (s : Site) (ty : Ty) (home : String) : Emit Unit := do
  let c ← read
  if let .named n := ty then if c.types.resources[n]? == some none then return
  let parent := (← get).ownerFailure
  let outer ← ownerRefusal
  let cleanup ← fresh; let ready ← fresh
  jump s ready; mark s cleanup
  clean s ty home outer
  mark s ready
  modify fun b => {b with ownerFailure := some cleanup, ownerParent := (home,parent)::b.ownerParent}

private def bindField (n : Token) (ty : Ty) (vs : Array String) : Emit Unit := do
  let env := (← read).types
  if n.text == "_" then guardPayload n.toSite ty vs; return
  if (coreType? env ty).isSome then
    bind n {name := vs[0]!, kind := .place, type := some ty}
    track n.toSite ty vs[0]!
  else
    guardPayload n.toSite ty vs
    let v := Value.ofOperands vs (kindOf env ty)
    bind n {name := v.operand, tail := v.tail, kind := v.kind, type := some ty}

/-- Core consumes every field of pack/inject, including words. Copy word values
    into disposable places; an owning field transfers directly. -/
private def payload (s : Site) (ty : Ty) (v : Value) : Emit (Array String) := do
  if (coreType? (← read).types ty).isSome then return #[v.operand]
  guardPayload s ty v.operands
  v.operands.mapM fun src => do let tmp ← slot; moveTo s tmp src; return tmp

/-- Copy only the requested metadata lanes. Unpacking is the operation
    that transfers ownership out of a record. -/
def metadataField? (eval : Expr → Emit Value) (base : Expr) (field : Token) : Emit (Option Value) := do
  let env := (← read).types
  let some ty ← typeOf? base | return none
  unless env.isRecord ty && env.ownerCount ty > 0 do return none
  let record ← eval base
  let mut offset := 0
  for (name,t) in env.fields ty do
    let count := Layout.carrierCount env t
    if name == field.text then
      let s := field.toSite
      let parent ← vacant ("ref<" ++ Layout.carrier env ty ++ ">")
      emit s ["ref.local",parent,record.operand]
      let mut values := #[]
      for i in [:count] do
        let child ← vacant "ref<word>"
        let output ← slot
        emit s ["ref.field",child,parent,"m" ++ toString (offset+i)]
        emit s ["ref.word",output,child]
        emit s ["drop",child]
        values := values.push output
      emit s ["drop",parent]
      guardPayload s t values
      return some (Value.ofOperands values (kindOf env t))
    offset := offset + count
  return none

private def inject (s : Site) (tag : String) (fields : Array String) (dst : String) : Emit Unit :=
  emit s (["inject",dst,tag] ++ fields.toList)

private def physicalEdge (p : Provider.CallPlan) (homes : Array String) (which : Bool)
    (env : TypeEnv) (expected : Array Ty) : Array String := Id.run do
  let edge := p.edge which
  let projected := edge.outputs.map fun i => homes[i]!
  let some singleton := edge.singleton | return projected
  let mut values := #[]
  let mut offset := 0
  for ty in expected do
    if env.isScalar ty then values := values.push (toString singleton)
    else
      let width := (carriers env ty).size
      values := values ++ projected.extract offset (offset+width)
      offset := offset+width
  return values

private def removeDuties (moved : Array String) : Emit Unit := do
  for (home,_) in (← get).ownerParent do
    unless moved.contains home do break
    removeDuty home

private def transferArgs (sym : String) (values : Array Value) : Emit Unit := do
  if let some sig := (← read).types.signatures[sym]? then
    let moved := (sig.modes.zip values).filterMap fun (mode,v) => if mode == .take then some v.operand else none
    removeDuties moved

/-- Provider outputs the caller materializes on one edge: fresh scalar word
    outputs and the checked copied-word snapshot. Each is released only after
    its Surface payload has been copied, while the element reference already
    closed before any Surface continuation. -/
private def materialized? (p : Provider.CallPlan) (formal : Provider.Formal) (index : Nat)
    (success : Bool) : Bool :=
  (!formal.entry && formal.ty == .word && (if success then formal.ok else formal.err)) ||
    (success && p.anchored.bind (·.copiedWord) == some index)

/-- Two resident certificates name the same lexical fact. -/
private def sameResident (a b : ResidentSite) : Bool :=
  a.producer == b.producer && a.role == b.role && a.parent == b.parent && a.binder == b.binder

/-- An anchored operation reuses the active resident's physical homes: the
    issuing adapter transports the parent view and the resident home is the
    iterator itself. No fresh reference opens here and neither home closes
    after the call; the lexical resident arm still owns both. -/
private def anchoredArguments (s : Site) (sym : String) (values : Array Value)
    (sites : Array Site) : Emit (Array Value) := do
  let c ← read
  let some p := c.providers[sym]? | return values
  let some transport := p.anchored | return values
  let some fn := c.fn | problem s "S_RESOURCE" "resident operations require checked ownership"
  let some fact := fn.residentCalls[s.key]?
    | problem s "S_RESOURCE" "resident operation lacks its ownership certificate"
  unless fact.operation == sym && fact.resident.role == transport.role do
    problem s "S_RESOURCE" "resident operation certificate differs from the call"
  unless (fn.exprs[s.key]?).bind (·.call) == some (.procedure sym) do
    problem s "S_RESOURCE" "resident operation certificate differs from the resolution"
  unless p.inputs[transport.parentInput]? == some transport.reference &&
      p.inputs[transport.residentInput]? == some transport.resident do
    problem s "S_RESOURCE" "resident operation transport mapping differs"
  let identity := fun (index : Nat) (what : String) => do
    let some arg := sites[index]?
      | problem s "S_RESOURCE" s!"resident operation {what} argument is missing"
    let some origin := fn.origins[arg.key]?
      | problem s "S_RESOURCE" s!"resident operation {what} lacks its origin certificate"
    return origin.toSite.key
  let parentIdentity ← identity transport.parentInput "parent"
  let binderIdentity ← identity transport.residentInput "iterator"
  unless fact.resident.parent == parentIdentity && fact.resident.binder == binderIdentity do
    problem s "S_RESOURCE" "resident operation certificate differs from its arguments"
  let some exit := c.residentExits.find? fun active => sameResident active.fact fact.resident
    | problem s "S_RESOURCE" "resident operation has no active resident exit"
  let mut replaced := values
  replaced := replaced.set! transport.parentInput {operand := exit.adapter, kind := .place}
  replaced := replaced.set! transport.residentInput {operand := exit.resident, kind := .place}
  return replaced

private def sourceCall (s : Site) (sym : String) (values : Array Value) (ty : Ty)
    (windows : Array CallWindow := #[]) (argSites : Array Site := #[]) : Emit Value := do
  let c ← read
  let values ← anchoredArguments s sym values argSites
  let args := values.flatMap (·.operands)
  openWindows s windows
  transferArgs sym values
  if let some p := c.providers[sym]? then
    if p.resident.isSome then problem s "S_RESOURCE" "a resident producer requires its certified lexical match"
    let anchored := p.anchored.isSome
    let yes <- fresh; let no <- fresh
    let homes ← callFrame s p args yes no
    let resume := fun (label : String) => do
      mark s label
      -- Anchored operations borrow the resident's own homes; the lexical arm
      -- closes them, never this call.
      unless anchored do
        for index in p.ownerViews.reverse do emit s ["drop",homes[index]!]
      closeWindows s windows
    if let some st := p.stored then
      resume no; jump s (← refusal)
      resume yes
      return ← storedResult s st homes[st.slot]! ty
    let alts := c.types.alternatives ty
    let linear := (coreType? c.types ty).isSome
    let outputs ← if linear then (carriers c.types ty).mapM vacant else (carriers c.types ty).mapM fun _ => slot
    let done_ ← fresh
    for (ok,tag,label) in [(true,"Ok",yes),(false,"Err",no)] do
      let idx := (alts.findIdx? (·.1 == tag)).get!
      resume label
      let (tag,expected) := alts[idx]!
      let actual := physicalEdge p homes ok c.types expected
      if linear then
        let mut offset := 0
        let mut fields := #[]
        for t in expected do
          let width := (carriers c.types t).size
          let part := actual.extract offset (offset+width)
          if (coreType? c.types t).isSome then fields := fields ++ part
          else
            for word in part do
              let saved ← slot; moveTo s saved word; fields := fields.push saved
          offset := offset+width
        inject s tag fields outputs[0]!
      else
        let mut offset := 0
        for t in expected do
          let width := (carriers c.types t).size
          guardPayload s t (actual.extract offset (offset+width))
          offset := offset+width
        moveTo s outputs[0]! (toString idx)
        for i in [1:outputs.size] do moveTo s outputs[i]! (actual[i-1]?.getD "0")
      for (f,i) in p.formals.zipIdx do
        if materialized? p f i ok then emit s ["drop",homes[i]!]
      jump s done_
    mark s done_
    return Value.ofOperands outputs (if linear then .place else kindOf c.types ty)
  let some l := c.links[sym]? | problem s "S_CALL" s!"missing checked owner call '{sym}'"
  let result ← invoke s l args ty none windows
  return if (coreType? c.types ty).isSome then {result with kind := .place} else result

/-- Named inputs already have their lexical cleanup. A taking expression
    needs a temporary until its siblings have been evaluated. -/
private def argument (eval : Expr → Emit Value) (n : Token) (index : Nat)
    (arg : Expr) (formal : Ty) (taking : Bool) : Emit Value := do
  let c ← read
  let temporary := taking && (coreType? c.types formal).isSome && !(arg matches .name _)
  if !temporary then return ← eval arg
  let some d := c.ownerOperands[n.toSite.key]?.bind (fun ds => ds[index]?.join)
    | problem arg.site "S_RESOURCE" "owning actual lacks its checked custody plan"
  let some info := c.fn.bind (fun f => f.exprs[arg.site.key]?)
    | problem arg.site "S_RESOURCE" "owning operand type is missing"
  unless d.identity == (n.toSite.key,index) && d.source.key == arg.site.key &&
      formal == d.ty && info.type == d.ty && info.call == d.producer do
    problem arg.site "S_RESOURCE" "checked owning operand plan does not match this call"
  let value ← eval arg
  track arg.site d.ty value.operand
  return value

def emitCall? (eval : Expr → Emit Value) (n : Token) (args : Array Expr) (info : ExprInfo) : Emit (Option Value) := do
  let c ← read
  let ty := info.type
  let resolution := info.call
  if let some (.procedure sym) := resolution then
    if let some sig := c.types.signatures[sym]? then
      if (coreType? c.types sig.result).isSome || sig.params.any (fun p => (coreType? c.types p.2).isSome) then
        let mut values := #[]
        let mut windows := #[]
        for (arg,i) in args.zipIdx do
          let formal := sig.params[i]!.2
          if let .view access := formal then
            let carrier := match access with
              | .words => Core.Ty.span | .bytes => .bytes | .mutableBytes => .mutbytes
            let (home,window) ← borrowArgument eval arg carrier
            values := values.push {operand := home,kind := .place}
            if let some w := window then windows := windows.push w
            continue
          let taking := sig.modes[i]? == some .take
          let value ← argument eval n i arg formal taking
          values := values.push value
        return some (← sourceCall n.toSite sym values ty windows (args.map (·.site)))
  let some storage := coreType? c.types ty | return none
  let dst ← vacant storage
  match resolution with
  | some (.record _) =>
    let mut fields := #[]
    let mut owners := #[]
    for (a,i) in args.zipIdx, f in c.types.fields ty do
      let v ← argument eval n i a f.2 true
      fields := fields ++ (← payload a.site f.2 v)
      if (coreType? c.types f.2).isSome then owners := owners.push v.operand
    emit n.toSite (["pack",dst] ++ fields.toList)
    removeDuties owners
  | some (.alternative _ ordinal) =>
    let (tag,fields) := (c.types.alternatives ty)[ordinal]!
    let mut outputs := #[]
    let mut owners := #[]
    for (arg,i) in args.zipIdx, field in fields do
      let v ← argument eval n i arg field true
      outputs := outputs ++ (← payload arg.site field v)
      if (coreType? c.types field).isSome then owners := owners.push v.operand
    inject n.toSite tag outputs dst
    removeDuties owners
  | _ => return none
  return some (← operand dst ty)

private structure MatchPayload where
  tag : String
  fields : Array (Ty × Array String)
  label : String
  /-- Provider output words used by this arm return to vacancy before its body. -/
  release : Array String := #[]

/-- A split provider already branches and supplies the fields of each alternative.
    Consume those edges directly for an immediate match. A first-class or stored
    variant keeps its normal representation and uses Core's consuming match. -/
private def openMatch (eval : Expr → Emit Value) (site : Site) (expr : Expr) (ty : Ty) :
    Emit (Array MatchPayload) := do
  let c ← read
  if let .call name args := expr then
    if let some p := c.providers[name.text]? then
      if p.stored.isNone && p.ownerViews.isEmpty && !p.formals.any (·.ty.isMemoryView) &&
          !c.ownerOperands.contains name.toSite.key then
        let values ← args.mapM eval
        transferArgs name.text values
        let yes ← fresh; let no ← fresh
        let homes ← callFrame expr.site p (values.flatMap (·.operands)) yes no
        let alternatives := c.types.alternatives ty
        let mut cases := #[]
        for (success,tag,label) in [(true,"Ok",yes),(false,"Err",no)] do
          let (_,expected) := (alternatives.find? (·.1 == tag)).get!
          let projected := physicalEdge p homes success c.types expected
          let mut offset := 0
          let mut fields := #[]
          for t in expected do
            let width := (carriers c.types t).size
            fields := fields.push (t,projected.extract offset (offset+width))
            offset := offset + width
          let release := p.formals.zipIdx.filterMap fun (formal,k) =>
            if materialized? p formal k success then some homes[k]! else none
          cases := cases.push {tag,fields,label,release}
        return cases
  let source ← eval expr
  removeDuty source.operand
  return (← destruct site ty source.operand).map fun (tag,fields,label) => {tag,fields,label}

private def matchOwner (eval : Expr → Emit Value) (block : Array Stmt → Emit Bool)
    (site : Site) (expr : Expr) (ty : Ty) (arms : Array (Token × Array Token × Array Stmt)) : Emit Bool := do
  let cases ← openMatch eval site expr ty
  let base ← get
  let done_ ← fresh
  let mut falls := false
  let mut next := base.toCleanup
  for (tag,names,stmts) in arms do
    let some arm := cases.find? (·.tag == tag.text)
      | problem tag.toSite "S_MATCH" s!"unknown owning alternative '{tag.text}'"
    mark tag.toSite arm.label
    modify fun b => {b with toCleanup := base.toCleanup, bounds := base.bounds}
    let alive ← withScope do
      -- Install every owner before guarding any scalar payload. A malformed
      -- provider word may precede a live owner in the declared alternative.
      for name in names, (ty,places) in arm.fields do
        if (coreType? (← read).types ty).isSome then bindField name ty places
      for name in names, (ty,places) in arm.fields do
        if (coreType? (← read).types ty).isSome then continue
        -- A wildcard is still range-checked, but no binding needs to survive
        -- release of the provider's output. Named word fields take a snapshot.
        let saved ← if name.text == "_" || arm.release.isEmpty then pure places else
          places.mapM fun home => do
            if !arm.release.contains home then return home
            let snapshot ← slot; moveTo name.toSite snapshot home; return snapshot
        bindField name ty saved
      for home in arm.release do emit tag.toSite ["drop",home]
      block stmts
    if alive then
      falls := true; next := (← get).toCleanup; jump tag.toSite done_
  if falls then mark site done_
  modify fun b => {b with toCleanup := next, bounds := base.bounds.afterWrite}
  return falls

/-- A certified lexical arm retains the provider adapter until its resident
    has ended. Intrinsic drops precede every parent trap cleanup. -/
private def matchResident (eval : Expr -> Emit Value) (block : Array Stmt -> Emit Bool)
    (site : Site) (expr : Expr) (p : Provider.CallPlan) (loan : Provider.ResidentPlan)
    (arms : Array (Prod Token (Prod (Array Token) (Array Stmt)))) : Emit Bool := do
  let c <- read
  let .call target args := expr | problem site "S_RESOURCE" "resident match requires its direct producer"
  let some fn := c.fn | problem site "S_RESOURCE" "resident match requires checked ownership"
  let some fact := fn.residentSites[expr.site.key]? | problem site "S_RESOURCE" "resident match lacks its ownership certificate"
  let some registered := c.types.residents[loan.role]? | problem site "S_RESOURCE" "resident role is unregistered"
  let some (.name parent) := args[loan.parentInput]? | problem site "S_RESOURCE" "resident parent must be named"
  unless fact.producer == target.text && fact.role == loan.role &&
      c.types.residentProducers[target.text]? == some loan.role &&
      registered.parentInput == loan.parentInput &&
      (fn.origins[parent.toSite.key]?).any (fun t => t.toSite.key == fact.parent) do
    problem site "S_RESOURCE" "resident ownership certificate differs from the call"
  let .result (.named role) err := (fn.exprs[expr.site.key]?).map (·.type) |>.getD (.named "")
    | problem site "S_RESOURCE" "resident call result differs"
  unless role == loan.role && p.ownerViews == #[loan.reference] do
    problem site "S_RESOURCE" "resident physical reference mapping differs"
  let values <- args.mapM eval
  let yes <- fresh
  let no <- fresh
  let homes <- callFrame expr.site p (values.flatMap (·.operands)) yes no
  let adapter := homes[loan.reference]!
  let resident := homes[loan.output]!
  let base <- get
  let done_ <- fresh
  let outer ← ownerRefusal
  let cleanup <- fresh
  let ready <- fresh
  let some (_,names,body) := arms.find? (fun (tag,_,_) => tag.text == "Ok")
    | problem site "S_MATCH" "resident match lacks success"
  let #[name] := names | problem site "S_MATCH" "resident success requires one lexical binder"
  unless fact.binder == name.toSite.key do problem name.toSite "S_RESOURCE" "resident binder certificate differs"
  mark site yes
  jump site ready
  mark site cleanup
  emit site ["drop",resident]
  emit site ["drop",adapter]
  jump site outer
  mark site ready
  modify fun b => {b with ownerFailure := some cleanup}
  let exitContext := ResidentExit.mk fact resident adapter base.ownerFailure c.loops
  let alive <- withReader (fun context => {context with residentExits := exitContext :: context.residentExits}) <| withScope do
    bind name {name := resident,kind := .place,immutable := true,type := some (.named role)}
    block body
  if alive then
    emit site ["drop",resident]
    emit site ["drop",adapter]
    jump site done_
  modify fun b => {b with toCleanup := base.toCleanup,bounds := base.bounds.afterWrite}
  mark site no
  emit site ["drop",adapter]
  let some (_,errors,body) := arms.find? (fun (tag,_,_) => tag.text == "Err")
    | problem site "S_MATCH" "resident match lacks refusal"
  let some refused := p.err.singleton | problem site "S_LIBRARY" "resident refusal requires a singleton"
  let refusedFalls <- withScope do
    for name in errors do bindField name err #[toString refused]
    block body
  let falls := alive || refusedFalls
  if falls then mark site done_
  modify fun b => {b with toCleanup := base.toCleanup,bounds := base.bounds.afterWrite}
  return falls

/-- Close loans in reverse acquisition order. A loop transfer closes only
    loans acquired inside its destination loop. -/
private def closeResidents (s : Site) (transfer := false) : Emit Unit := do
  let c ← read
  for loan in c.residentExits do
    if transfer && loan.loop != c.loops then break
    emit s ["drop",loan.resident]
    emit s ["drop",loan.adapter]
    modify fun b => {b with ownerFailure := loan.outerFailure}

/-- Settle only the owners explicitly marked by a using scope, innermost first.
    The carried error is updated only by a failing replacement terminal. -/
private def returnError (publish : Site → Value → Emit Unit) (s : Site) (error : Value) : Emit Unit := do
  let c ← read
  let b ← get
  let returnTy := c.fn.get!.result
  let .result _ errorTy := returnTy | problem s "S_RESULT" "missing error contract"
  let carry ← payload s errorTy error
  closeResidents s
  for (place,ty,replace) in b.ownerScopes.reverse do
    removeDuty place
    let .named n := ty | problem s "S_SCOPE" "scope terminal requires a named resource"
    let some (some finish) := c.types.resources[n]? | problem s "S_SCOPE" "scoped owner requires a terminal"
    let some sig := c.types.signatures[finish]? | problem s "S_SCOPE" "missing typed scoped terminal"
    let v ← sourceCall s finish #[{operand := place,kind := .place}] sig.result
    if replace then
      let keep ← fresh; let replace_ ← fresh
      emit s ["eq",v.operand,"0","->",keep,replace_]
      mark s replace_; Aggregate.assignWords s carry v.tail; jump s keep; mark s keep
  if let some physical := coreType? c.types returnTy then
    let result ← vacant physical
    inject s "Err" carry result
    publish s {operand := result,kind := .place}
  else
    let words := #["1"] ++ carry ++ Array.replicate (c.types.width returnTy - 1 - carry.size) "0"
    publish s (Value.ofOperands words)
  modify fun st => {st with toCleanup := b.toCleanup}

/-- Propagation is an expression edge. Use the cleanup stack left after the
    operand returns, including when its call took the innermost marked owner. -/
def propagate? (eval : Expr → Emit Value) (publish : Site → Value → Emit Unit)
    (tok : Token) (e : Expr) : Emit (Option Value) := do
  let c ← read
  let some ty@(.result good bad) ← typeOf? e | return none
  let s := tok.toSite
  if (coreType? c.types ty).isNone then
    if (← get).ownerScopes.isEmpty && c.residentExits.isEmpty &&
        (coreType? c.types c.fn.get!.result).isNone then return none
    let failed := fun (site : Site) (result : Value) =>
      returnError publish site (Value.ofOperands (result.tail.extract 0 (c.types.width bad)))
    return ← Aggregate.propagate? eval failed tok e
  let source ← eval e
  removeDuty source.operand
  let arms ← destruct s ty source.operand
  let (_,errors,no) := arms[1]!
  mark s no
  returnError publish s (Value.ofOperands errors[0]!.2)
  let (_,wins,yes) := arms[0]!
  mark s yes
  guardPayload s good wins[0]!.2
  return some (Value.ofOperands wins[0]!.2 (kindOf c.types good))

def emitStatement? (eval : Expr → Emit Value) (block : Array Stmt → Emit Bool)
    (publish : Site → Value → Emit Unit) (st : Stmt) : Emit (Option Bool) := do
  let c ← read
  match st with
  | .matchValue t e arms =>
    if let .call target _ := e then
      if let some p := c.providers[target.text]? then
        if let some loan := p.resident then
          return some (<- matchResident eval block t.toSite e p loan arms)
    let some ty <- typeOf? e | return none
    if (coreType? c.types ty).isSome then return some (← matchOwner eval block t.toSite e ty arms)
  | .usingOwner policy n e =>
    let some resultTy@(.result good bad) ← typeOf? e | problem n.toSite "S_SCOPE" "expected an acquisition Result"
    let source ← eval e
    removeDuty source.operand
    let arms ← destruct e.site resultTy source.operand
    let (_,errors,no) := arms[1]!
    mark e.site no
    guardPayload e.site bad errors[0]!.2
    returnError publish e.site (Value.ofOperands errors[0]!.2)
    let (_,wins,yes) := arms[0]!
    mark e.site yes
    let owner := wins[0]!.2
    bindField n good owner
    modify fun b => {b with ownerScopes := b.ownerScopes.push (owner[0]!,good,policy.text == "replace")}
    return some true
  | .bind n _ e =>
    let some ty ← typeOf? e | return none
    if (coreType? c.types ty).isSome then
      let source ← eval e
      if let .name _ := e then removeDuty source.operand
      bindField n ty #[source.operand]
      return some true
  | .unpack t names e =>
    let some ty ← typeOf? e | return none
    if (coreType? c.types ty).isSome then
      let fields := c.types.fields ty
      let source ← eval e; removeDuty source.operand
      let places ← fields.mapM fun (_,field) => (carriers c.types field).mapM vacant
      emit t.toSite (["unpack",source.operand] ++ (places.flatMap id).toList)
      -- A later owning field is already live if an earlier numeric guard traps.
      for owning in [true,false] do
        for n in names, (_,field) in fields, homes in places do
          if (coreType? c.types field).isSome == owning then bindField n field homes
      return some true
  | .transfer t => closeResidents t.toSite true
  | .ret s (some e) =>
    if !(← get).ownerScopes.isEmpty then
      if let .call tag #[arg] := e then
        if tag.tagName == "Err" then
          returnError publish s (← eval arg)
          return some false
    if let some loan := c.residentExits.head? then
      let some fn := c.fn | problem s "S_RESOURCE" "resident return requires checked metadata"
      let some proof := fn.residentReturns[s.key]?
        | problem s "S_RESOURCE" "resident return lacks its ownership certificate"
      unless proof.resident.producer == loan.fact.producer &&
          proof.resident.role == loan.fact.role && proof.resident.parent == loan.fact.parent &&
          proof.resident.binder == loan.fact.binder && proof.result == fn.result &&
          residentReturnShape c.types fn.result do
        problem s "S_RESOURCE" "resident return certificate differs from its lexical arm"
      let value <- eval e
      let copied <- value.operands.mapM fun source => do
        let home <- slot
        moveTo s home source
        return home
      Aggregate.guardValue guardScalar s fn.result copied
      closeResidents s
      publish s (Value.ofOperands copied value.kind)
      return some false
    let some ty ← typeOf? e | return none
    if (coreType? c.types ty).isSome then
      let result ← eval e; removeDuty result.operand
      publish s result
      return some false
  | _ => pure ()
  return none

/-- A private taking helper owns its parameter from entry, including on a checked
    arithmetic or domain-conversion trap before its first explicit terminal. -/
def enter (site : Site) (fn : CheckedFunction) (layout : ProcedureLayout) : Emit Unit := do
  let c ← read
  if let some sig := c.types.signatures[fn.decl.name.text]? then
    for (_,ty) in fn.params, mode in sig.modes, places in layout.inputs do
      if mode == .take && (coreType? c.types ty).isSome then track site ty places[0]!

end Vive.Surface.Ownership
