-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration.Builder
import Vive.Core.Check.Arguments
import Vive.Core.Check.ResultSlots

/-! Resolve each invocation against the current frame, materialize loans,
    and emit the checked call and its cleanup. -/
namespace Vive.Core.Check.Elaboration

inductive Operand where
  | discard
  | place (name : String) (slot : Nat) (window : Option CallWindow)
  deriving Inhabited

def Operand.actual? : Operand → Option (Nat × Option CallWindow)
  | .discard => none | .place _ i w => some (i,w)

private def unusedResult (pc pos : Nat) := s!"unused result {pc}.{pos}"

/-- The reference return restores actuals in formal order. When two
    fresh byte descriptors share a destination, the last one is visible
    in the caller. Give earlier descriptors independent storage so the
    callee can initialize its results in any order. -/
private def freshByteResult (formal : Slot) (window : Option CallWindow) :=
  !formal.live && formal.ty.byteCarrier == .bytes && window.isNone

private def byteOutput : Operand × Slot → Option Nat
  | (.place _ i window,formal) => if freshByteResult formal window then some i else none
  | _ => none

private def loanType (callee : Proc) (types : List Ty) (src formal : Slot) (w : Option CallWindow) : Ty :=
  if types.isEmpty || (w.isNone && !(src.ty.referent matches .array .. | .slice .. | .buf .. | .named ..)) then formal.ty
  else formal.ty.subst (callee.params.zip types)

/-- Element projections open a local descriptor. Inline arrays also
    have a known full extent when passed as a slice. -/
private def rangeBounds? (slots : Array Slot) (source formal : Ty) (window : Option CallWindow) (live : Bool) :
    Option (String × String) := do
  guard live
  if let some w := window then
    guard ((formal matches .slice _) || (formal.isTypedView && !source.isByteView))
    let word : Arg → String := fun | .lit v => toString v | .reg i => slots[i]!.name
    return (word w.start, word w.count)
  let .slice _ := formal | none
  let .array n _ := source.referent | none
  return ("0", toString n)

/-- Reuse an existing window only at the same element type. A scalar
    array can lend either its elements or the whole inline array. -/
inductive LoanForm where
  | bytes | elements | place
  deriving DecidableEq, Hashable

abbrev LoanKey := Nat × LoanForm
abbrev CallLoans := Std.HashMap LoanKey Nat

private def elementForm? (src dst : Ty) (w : Option CallWindow) (records : List Record) : Option LoanForm := do
  let (extent,_) ← src.elementLoan? dst records
  guard (w.isNone || (extent matches .fixed ..))
  if dst.isByteView then return .bytes
  return if extent matches .place _ then .place else .elements

/-- Split off the final window before resolving its parent. An opening
    bracket inside quoted bytes belongs to the payload. -/
@[inline] def splitActual (token : String) : String × String :=
  if token.back != ']' then (token,"") else
    let pos := (token.revFind (· == '[')).getD token.endPos
    (token.extract 0 pos, token.extract pos token.endPos)

/-- A resolved target may use a private symbol outside the source grammar.
    Parse type arguments only for an unresolved application. -/
@[inline] def readTarget (params : List String) (line : Line) (spec : String) : Result (String × List Ty) :=
  match line.resolvedCall with
  | some [] => pure (spec,[])
  | some ts => pure (spec.takeWhile (· != '<'),ts)
  | none => do
    let (name,spellings) ← nameArg spec
    pure (name,← spellings.mapM (parseTy params))

def prepareCall (p : Program) (scope : ProcedureScope) (methods : MethodTable) (d visible : Proc)
    (b : Builder) (line : Line) (pc : Nat) (invocation : Vive.Source.Invocation)
    (matchResults : Std.HashSet String) (frames : Frames visible := .ofProc visible) : Result Builder := do
  let ⟨spec,source,edge⟩ := invocation
  let (name,spelled) ← readTarget d.params line spec
  let callee ← scope.resolveCall d.layoutSite name
  let tokens ← source.bind name (ValueInputs.bindings d) callee.args.length
  let mut b := b
  let values := Std.HashSet.ofList callee.valueInputs
  let mut boundNames : Array (Option String) := #[]
  for (token,formal) in tokens.zip callee.args do
    if token == "_" && !visible.slots.any (·.name == "_") then
      boundNames := boundNames.push none
    else
      let (base,window) := splitActual token
      let (state,root) ← b.literal d line base
      let (places,place) ← PlaceOperands.actual p.records d line state.toBuilder root (some formal)
        (values.contains formal.name)
      b := {state with toBuilder := places}
      boundNames := boundNames.push (some (place ++ window))
  let frame := b.frame visible
  let actualScope := frames.scope b
  let operands : List Operand ← boundNames.toList.zipIdx.mapM fun (actual,pos) => do
    let some n := actual | return .discard
    let (i,w) ← actualScope.callActual n pos
    return .place n i w
  let read := Ordinals.ofArray frame actualScope.slots (by
    simp only [actualScope, Frames.scope_eq, frame, OperandScope.ofProc])
  let types ← callTypes callee frame spelled (operands.map Operand.actual?) methods read
  let mut names := #[]
  let mut actuals := #[]
  -- Byte windows of one lender must share a descriptor for separation checks.
  let roots := Thunk.mk fun _ => callee.args.foldl (init := ({} : Std.HashSet String))
    fun seen arg => arg.roots.foldl (·.insert ·) seen
  let mut callLoans : CallLoans := {}
  let mut drops : Array Line := #[]
  let bound := (operands.zip callee.args).zipIdx
  let last := Thunk.mk fun _ => ResultSlots.latest byteOutput bound
  let size := b.slots.size
  for ((operand,formal),pos) in bound do
    match operand with
    | .place n i w =>
      let src := b.slots[i]!
      let ty := loanType callee types src formal w
      let range := rangeBounds? b.slots src.ty ty w formal.live
      let loan := elementForm? src.ty ty w p.records
      let elements := loan.isSome
      if freshByteResult formal w && ResultSlots.overridden last.get i pos then
        let temp := unusedResult pc pos
        let slot := b.slots[i]!
        let localSlot : Slot := {name := temp, ty := slot.ty, brand := slot.brand, location := some line.location}
        names := names.push temp
        actuals := actuals.push (b.slots.size,none)
        b := {b.push localSlot with discards := true}
      else if let some (first,count) := range then
        if roots.get.contains formal.name then
          throw s!"slice loan to '{name}.{formal.name}' cannot escape the call"
        let resident := PlaceOperands.lendsRange src.ty ty
        let base := if resident then b.toBuilder.lend line src.name ty true else b.toBuilder
        let parent := if resident then base.slots.back!.name else src.name
        let j := base.slots.size
        let temp := s!"slice loan {j}"
        let failure : Continuation := match edge.insertOnSuccess with | .next => .propagate | other => other
        let op := if ty.isTypedView then "view.open" else "slice.open"
        let opener : Line := {location := line.location, content := [op,temp,parent,first,count] ++ failure.words}
        names := names.push temp
        actuals := actuals.push (j,none)
        let descriptor : Slot := {name := temp, ty, location := some line.location}
        b := {b with viewInputs := true, slots := base.slots.push descriptor,
                     positions := base.positions.push descriptor, before := base.before.push opener}
      else if formal.live && (elements || src.ty.lendsOctets ty) then
        if elements && roots.get.contains formal.name then
          throw s!"element loan to '{name}.{formal.name}' cannot escape the call"
        let key : LoanKey := (i,loan.getD .bytes)
        let j := callLoans.getD key b.slots.size
        if j == b.slots.size then
          b := {b with toBuilder := b.toBuilder.lend line src.name ty elements}
          callLoans := callLoans.insert key j
        else if ty.byteCarrier == .mutbytes then
          b := b.modify j (fun s => {s with ty}) (fun _ => rfl)
        names := names.push (b.slots[j]!.name ++ (n.drop b.slots[i]!.name.length))
        actuals := actuals.push (j,w)
      else
        names := names.push n
        actuals := actuals.push (i,w)
    | .discard =>
      let ty := formal.ty.subst (callee.params.zip types)
      unless ty.isScalar && callee.isFreshSuccessResult formal do
        throw s!"cannot discard '{name}.{formal.name}': expected a vacant scalar returned only on success"
      let n := unusedResult pc pos
      actuals := actuals.push (b.slots.size, none)
      let updated := b.push {name := n, ty, location := some line.location}
      b := {updated with discards := true}
      names := names.push n
      drops := drops.push {location := line.location, content := ["drop",n]}
  for n in tokens do
    if matchResults.contains n then
      let i ← b.index n
      let rename := fun root => (tokens.zip names.toList).lookup root |>.getD root
      let origins := b.slots[i]!.origins.map (·.map rename)
      b := b.modify i (fun s => {s with origins}) (fun _ => rfl)
  let final := if b.slots.size == size then frame else b.frame visible
  let ordinals : Ordinals final :=
    if h : b.slots.size == size then (show frame = final by simp [final,h]) ▸ read
    else .ofArray final (frames.scope b).slots (by
      simp [final,h,Frames.scope_eq,OperandScope.ofProc])
  let op ← resolveCall p methods final callee types actuals.toList ordinals
  let next := edge.success?.elim (some (pc+1)) (d.labels.lookup ·)
  let returning := (next.bind (d.body[·]?)).any fun l => l.words == ["return","ok"] || l.words == ["return","err"]
  let cleanup := !drops.isEmpty && !returning
  let emitted := if cleanup then edge.insertOnSuccess else edge
  let atCall := b.lines.size + b.before.size
  let line := {line with content := .invoke ⟨spec,{source with operands := if names.isEmpty then none else some names.toList},emitted⟩}
  b := {(b.addLine line) with calls := b.calls.insert atCall (op,emitted)}
  if cleanup then
    b := {b with lines := b.lines ++ drops}
    if let some dest := edge.success? then
      if next != some (pc+1) then b := b.addLine {location := line.location, content := ["jump",dest]}
  return b

end Vive.Core.Check.Elaboration
