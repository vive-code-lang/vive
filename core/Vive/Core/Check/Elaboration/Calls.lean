-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Core.Aliases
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

/-- Keep each source name and physical operand at the same formal position.
    Loan descriptors and discarded outputs belong to this call. -/
structure CallArgs where
  builder : Builder
  actuals : Array (Nat × Option CallWindow) := #[]
  names : Array String := #[]
  loans : CallLoans := {}
  drops : Array Line := #[]

@[inline] def CallArgs.push (args : CallArgs) (name : String) (slot : Nat) (window : Option CallWindow := none) : CallArgs :=
  {args with names := args.names.push name, actuals := args.actuals.push (slot,window)}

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

/-- Bind literals and field places before reading any ordinal. This lets
    inference process all operands in one shared frame. -/
@[inline] def bindNames (records : List Record) (frames : Frames visible d) (callee : Proc) (line : Line)
    (b : Builder) (tokens : List String) : Result (Builder × Array (Option String)) := do
  let values := Std.HashSet.ofList callee.valueInputs
  let mut bound : Builder × Array (Option String) := (b,#[])
  for (token,formal) in tokens.zip callee.args do
    if token == "_" && !frames.scope.contains "_" then
      bound := (bound.1,bound.2.push none)
    else
      let (base,window) := splitActual token
      let (state,root) ← bound.1.literal d line base
      let (places,place) ← PlaceOperands.actual records d line state.toBuilder root (some formal)
        (values.contains formal.name) frames.declared
      bound := ({state with toBuilder := places},bound.2.push (some (place ++ window)))
  return bound

/-- How the call passes a supplied place. The source name, ordinal
    and possible window belong to the operand itself. -/
inductive PlaceStorage where
  | direct
  | shadow (src : Slot)
  | range (src : Slot) (ty : Ty) (first count : String)
  | loan (src : Slot) (ty : Ty) (kind : Option LoanForm)

/-- An omitted output needs only its scalar type. An explicit place
    can use its own slot, a separate result, a range or a shared loan. -/
abbrev Operand.Storage : Operand → Type
  | .discard => Ty
  | .place .. => PlaceStorage

/-- Decide how to pass one operand before changing the caller's frame. -/
@[inline] private def selectStorage (records : List Record) (callee : Proc) (name : String) (types : List Ty)
    (roots : Thunk (Std.HashSet String)) (last : Thunk (Std.HashMap Nat Nat))
    (slots : Array Slot) (formal : Slot) (pos : Nat) : (operand : Operand) → Result operand.Storage
  | .discard => do
    let ty := formal.ty.subst (callee.params.zip types)
    unless ty.isScalar && callee.isFreshSuccessResult formal do
      throw s!"cannot discard '{name}.{formal.name}': expected a vacant scalar returned only on success"
    return ty
  | .place _ i w => do
    let src := slots[i]!
    if freshByteResult formal w && ResultSlots.overridden last.get i pos then return .shadow src
    let ty := loanType callee types src formal w
    if let some (first,count) := rangeBounds? slots src.ty ty w formal.live then
      if roots.get.contains formal.name then
        throw s!"slice loan to '{name}.{formal.name}' cannot escape the call"
      return .range src ty first count
    let kind := elementForm? src.ty ty w records
    if formal.live && (kind.isSome || src.ty.lendsOctets ty) then
      if kind.isSome && roots.get.contains formal.name then
        throw s!"element loan to '{name}.{formal.name}' cannot escape the call"
      return .loan src ty kind
    return .direct

def CallArgs.unused (args : CallArgs) (line : Line) (pc pos : Nat)
    (ty : Ty) (brand : Option IR.FieldIdentity) (drop : Bool) : CallArgs :=
  let n := unusedResult pc pos
  let slot : Slot := {name := n, ty, brand, location := some line.location}
  {args.push n args.builder.slots.size with
    builder := {args.builder.push slot with discards := true}
    drops := if drop then args.drops.push {location := line.location, content := ["drop",n]} else args.drops}

/-- Physical storage and cleanup for a single selected operand. -/
def CallArgs.issue (args : CallArgs) (line : Line) (pc : Nat) (edge : Continuation) (pos : Nat) :
    (op : Operand) → op.Storage → CallArgs
  | .discard, ty => args.unused line pc pos ty none true
  | .place n i w, .direct => args.push n i w
  | .place .., .shadow src => args.unused line pc pos src.ty src.brand false
  | .place .., .range src ty first count =>
    let current := args.builder
    let resident := PlaceOperands.lendsRange src.ty ty
    let base := if resident then current.toBuilder.lend line src.name ty true else current.toBuilder
    let parent := if resident then base.slots.back!.name else src.name
    let j := base.slots.size
    let temp := s!"slice loan {j}"
    let failure : Continuation := match edge.insertOnSuccess with | .next => .propagate | other => other
    let op := if ty.isTypedView then "view.open" else "slice.open"
    let opener : Line := {location := line.location, content := [op,temp,parent,first,count] ++ failure.words}
    let descriptor : Slot := {name := temp, ty, location := some line.location}
    let builder := {current with
      viewInputs := true, slots := base.slots.push descriptor,
      positions := base.positions.push descriptor, before := base.before.push opener}
    {args.push temp j with builder}
  | .place n i w, .loan src ty kind =>
    let current := args.builder
    let key : LoanKey := (i,kind.getD .bytes)
    let j := args.loans.getD key current.slots.size
    let shared :=
      if j == current.slots.size then
        let builder := {current with toBuilder := current.toBuilder.lend line src.name ty kind.isSome}
        {args with builder, loans := args.loans.insert key j}
      else if ty.byteCarrier == .mutbytes then
        {args with builder := current.modify j (fun s => {s with ty}) (fun _ => rfl)}
      else args
    shared.push (shared.builder.slots[j]!.name ++ n.drop src.name.length) j w

/-- Materialize the typed operands in formal order. Temporary descriptors
    and unused results belong to this invocation. -/
def materializeArgs (records : List Record) (callee : Proc) (name : String) (types : List Ty)
    (line : Line) (pc : Nat) (edge : Continuation) (b : Builder) (operands : List Operand) : Result CallArgs := do
  let mut args : CallArgs := {builder := b}
  -- Byte windows of one lender must share a descriptor for separation checks.
  let roots := deferredIndex fun _ => callee.args.foldl (init := ({} : Std.HashSet String))
    fun seen arg => arg.roots.foldl (·.insert ·) seen
  let bound := (operands.zip callee.args).zipIdx
  let last := deferredIndex fun _ => ResultSlots.latest byteOutput bound
  for ((operand,formal),pos) in bound do
    let mode ← selectStorage records callee name types roots last args.builder.slots formal pos operand
    args := args.issue line pc edge pos operand mode
  return args

/-- Match-bound results use the names of the materialized lenders. -/
@[inline] def CallArgs.rebindResults (args : CallArgs) (tokens : List String)
    (matchResults : Std.HashSet String) : Result Builder := do
  if matchResults.isEmpty then return args.builder
  let bindings := tokens.zip args.names.toList
  let mut b := args.builder
  for n in tokens do
    if matchResults.contains n then
      let i ← b.index n
      let rename := fun root => (bindings.lookup root).getD root
      let origins := b.slots[i]!.origins.map (·.map rename)
      b := b.modify i (fun s => {s with origins}) (fun _ => rfl)
  return b

/-- Drop discarded scalars on the success edge unless it returns directly.
    Resume a named continuation after the drops when it is not next. -/
@[inline] def CallArgs.cleanup (args : CallArgs) (d : Proc) (pc : Nat)
    (edge : Continuation) (loc : String) : Array Line :=
  if args.drops.isEmpty then #[] else
    let dest := edge.success?
    let next := dest.elim (some (pc+1)) (d.labels.lookup ·)
    let returning := (next.bind (d.body[·]?)).any fun l => l.words == ["return","ok"] || l.words == ["return","err"]
    if returning then #[] else
      match dest with
      | some label =>
        if next != some (pc+1) then args.drops.push {location := loc, content := ["jump",label]} else args.drops
      | none => args.drops

/-- Name and window lookup uses only the indexed slots. -/
@[inline] def Frames.actual (f : Frames visible d) (b : Builder) :=
  let scope := if b.slots.size == b.originalArity then f.scope
               else OperandScope.fromNames visible b.slots b.positions
  scope.callActual

@[inline] def Frames.operands (frames : Frames visible d) (b : Builder) (boundNames : Array (Option String)) :
    Result (List Operand) :=
  let actual := frames.actual b
  boundNames.toList.zipIdx.mapM fun (word,pos) => do
    let some n := word | return .discard
    let (i,w) ← actual n pos
    return .place n i w

/-- A mixed module can supply an inferred procedure after parsing the
    caller. Suggest a local case only after final procedure resolution. -/
private def calleeIssue (p : Program) (scope : ProcedureScope) (d : Proc) (name reason : String) :=
  if !scope.names.contains name && p.records.any (fun r => r.origin == d.origin && r.cases.any (·.1 == name)) then
    s!"{reason}. To construct this case, annotate the destination with its variant type"
  else reason

def prepareCall (p : Program) (scope : ProcedureScope) (methods : MethodTable) (d visible : Proc)
    (b : Builder) (line : Line) (pc : Nat) (invocation : Vive.Source.Invocation)
    (matchResults : Std.HashSet String) (frames : Frames visible d := .ofProc visible d) : Result Builder := do
  let ⟨spec,source,edge⟩ := invocation
  let (name,spelled) ← readTarget d.params line spec
  let callee ← (scope.resolveCall d.layoutSite name).mapError (calleeIssue p scope d name)
  let tokens ← source.bind name (ValueInputs.bindings d) callee.args.length
  let (b,boundNames) ← bindNames p.records frames callee line b tokens
  let operands ← frames.operands b boundNames
  let types ← callTypes callee (frames.read b) spelled (operands.map Operand.actual?) methods
  let args ← materializeArgs p.records callee name types line pc edge b operands
  let b ← args.rebindResults tokens matchResults
  let op ← resolveCall p methods (frames.read b) callee types args.actuals.toList
  let cleanup := args.cleanup d pc edge line.location
  let emitted := if !cleanup.isEmpty then edge.insertOnSuccess else edge
  let atCall := b.lines.size + b.before.size
  let source := {source with operands := if args.names.isEmpty then none else some args.names.toList}
  let placed := b.addLine {line with content := .invoke ⟨spec,source,emitted⟩}
  return {placed with lines := placed.lines ++ cleanup, calls := b.calls.insert atCall (op,emitted)}

end Vive.Core.Check.Elaboration
