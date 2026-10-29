import Vive.Values.ByteMap
import Vive.Values.Check.Resolve
import Vive.Values.ExclusiveSlices
import Vive.Values.ScalarInputs
import Vive.Values.Parallel
import Vive.Values.TableCheck
import Vive.Values.VacantSuffix

/-! Check element procedures once, with the element type abstract. Each edge of a
    fallible move carries its own ownership state; a caller applies exactly the
    signature checked at the callee's returns. -/
namespace Vive.Values

open Check

/-- This label contains whitespace and cannot be spelled as a source token. -/
private def refusalLabel := "return err"

/-- A standalone final `?` branches to an ordinary refusal. Share one return
    block, including an existing source `return err` when one is present. -/
private def expandRefusals (d : Proc) : Proc := Id.run do
  let propagates := fun (line : Line) => line.words.getLast? == some "?"
  let some first := d.body.find? propagates | return d
  let target := d.body.findIdx? (·.words == ["return", "err"])
  let body := d.body.map fun line => if propagates line then
    { line with words := line.words.dropLast ++ ["else", refusalLabel] } else line
  return { d with
    labels := (refusalLabel, target.getD d.body.size) :: d.labels
    body := if target.isSome then body else body.push { location := first.location, words := ["return", "err"] } }

private def SlotState.present : SlotState → Option Bool
  | .vacant => some false | .maybeScalar => none | _ => some true

private abbrev Live := Array SlotState

private def requireState (d : Proc) (s : Live) (i : Nat) (want : Bool) : Result Unit := do
  unless s[i]!.present == some want do
    let reason := if want then "is not definitely live (possibly moved, dropped, or uninitialized)" else "must be vacant"
    throw s!"'{(slotAt d i).name}' {reason}"

private def newValue (d : Proc) (s : Live) (i : Nat) : Result Unit := do
  unless (slotAt d i).ty.isScalar do requireState d s i false

private def readWord (d : Proc) (s : Live) : Arg → Result Unit
  | .lit _ => pure ()
  | .reg i => requireState d s i true

private def mark (s : Live) (i : Nat) (live : Bool) : Live := s.set! i (if live then .live else .vacant)

private def borrowState (d : Proc) (s : Live) (dst src : Nat) (field : Option Nat := none)
    (otherSources : List Nat := []) : Result SlotState := do
  let slot := slotAt d dst
  let some name := slot.loanFrom | return .fromOrigins src otherSources field
  let root ← slotIndex d name
  let others ← slot.otherOrigins.mapM (slotIndex d)
  let roots := root :: others
  unless (src :: otherSources).all (CoveredBy.accepts s roots) do
    throw s!"reference result '{slot.name}' must derive from '{String.intercalate "|" (name :: slot.otherOrigins)}'"
  return .fromOrigins root others

/-- A nested position transfers only through a live local ref.field of the
    wrapper's immutable root. Recreating that projection needs no runtime data. -/
private def nestedPosition? (p : Program) (d : Proc) (s : Live) (wrapper root : Nat)
    (fields : List Nat) : Result (Option (Nat × Nat)) := do
  let [inner] := fields | return none
  let some childName := (slotAt d inner).loanFrom | return none
  let .named name _ := (slotAt d wrapper).ty | throw "expected scoped wrapper"
  let some (index, _) := (← findRecord p name).rootProjection? p.records | throw "expected scoped projection"
  let child ← slotIndex d childName
  ScopedRecords.checkField s[child]! root index
  return some (inner, child)

/-- Packing and unpacking route each nested position through its own declared
    view. The order comes from the two named fields, not their nominal types. -/
private def pairedMembers (p : Program) (d : Proc) (wrapper left right : Nat)
    (fields : List Nat) : Result (Nat × Nat) := do
  let .named name _ := (slotAt d wrapper).ty | throw "expected paired record"
  let some (i,j) := (← findRecord p name).pairIndices? | throw "expected paired fields"
  let a := fields[i]!
  let b := fields[j]!
  for (member, root) in [(a,left), (b,right)] do
    let some view := (slotAt d member).loanFrom | throw "paired field must name its exact view"
    unless (← slotIndex d view) == root do throw "paired field belongs to a different view"
  return (a,b)

private def declaredLoan (d : Proc) (slot : Slot) (first : Nat) : Result SlotState := do
  if let some second := slot.secondView then return .paired first (← slotIndex d second)
  return .fromOrigins first (← slot.otherOrigins.mapM (slotIndex d))

private def effect (p : Program) (d : Proc) (s : Live) (op : Op) : Result (Live × Live) := do
  let read := fun i => requireState d s i true
  let available := fun i => do
    if SlotState.hasLoan s i then throw s!"'{(slotAt d i).name}' has a live read span or reference"
  let need := fun i => do read i; available i
  let word := readWord d s
  let fresh := fun i => do available i; newValue d s i
  -- A failed primitive leaves every slot untouched; calls use the declared error exit.
  let unchanged := fun (success : Result Live) => do return (← success, s)
  match op with
  | .joinStart => pure (s, s)
  | .scalar dst op => unchanged do fresh dst; op.inputs.forM need; pure (mark s dst true)
  | .set dst a | .countZeros _ dst a => unchanged do fresh dst; word a; pure (mark s dst true)
  | .bin _ dst a b => unchanged do fresh dst; word a; word b; pure (mark s dst true)
  | .divmod q r a b => unchanged do
    fresh q; fresh r; word a; word b; pure (mark (mark s q true) r true)
  | .cmp _ a b => unchanged do word a; word b; pure s
  | .lookup index _ => unchanged do need index; pure s
  | .select _ dst a b yes no => unchanged do
    fresh dst; [a, b, yes, no].forM word; pure (mark s dst true)
  | .move src dst => unchanged do
    need src; fresh dst
    let moved := mark s src false
    if let some root := (slotAt d dst).loanFrom then
      let parent ← slotIndex d root
      if let some name := (slotAt d dst).secondView then
        let second ← slotIndex d name
        ScopedRecords.checkPair s[src]! parent second
        return moved.set! dst (.paired parent second)
      ScopedRecords.checkSource s[src]! parent
      pure (moved.set! dst (.borrowed parent))
    else pure (mark moved dst true)
  | .compactClose dst src => unchanged do need src; fresh dst; pure (mark (mark s src false) dst true)
  | .compactOpen dst src start => unchanged do
    need src; fresh dst; word start; pure (mark (mark s src false) dst true)
  | .drop i => unchanged do need i; pure (mark s i false)
  | .pack dst fields => unchanged do
    fresh dst; fields.forM need
    let moved := fields.foldl (fun a i => mark a i false) s
    if let some root := (slotAt d dst).loanFrom then
      let parent ← slotIndex d root
      read parent
      if let some name := (slotAt d dst).secondView then
        let second ← slotIndex d name
        read second
        let (a,b) ← pairedMembers p d dst parent second fields
        ScopedRecords.checkSource s[a]! parent
        ScopedRecords.checkSource s[b]! second
        return moved.set! dst (.paired parent second)
      if let some (inner, child) ← nestedPosition? p d s dst parent fields then
        ScopedRecords.checkSource s[inner]! child
      pure (moved.set! dst (.borrowed parent))
    else pure (mark moved dst true)
  | .unpack src fields => unchanged do
    need src; fields.forM fresh
    let opened := fields.foldl (fun a i => mark a i true) (mark s src false)
    if let some root := (slotAt d src).loanFrom then
      let parent ← slotIndex d root
      if let some name := (slotAt d src).secondView then
        let second ← slotIndex d name
        ScopedRecords.checkPair s[src]! parent second
        let (a,b) ← pairedMembers p d src parent second fields
        return (opened.set! a (.borrowed parent)).set! b (.borrowed second)
      if let some (inner, child) ← nestedPosition? p d s src parent fields then
        ScopedRecords.checkSource s[src]! parent
        return opened.set! inner (.borrowed child)
    pure opened
  | .alloc dst n | .init dst n | .sinit dst n => unchanged do fresh dst; word n; pure (mark s dst true)
  | .fromWords dst values => unchanged do fresh dst; values.forM word; pure (mark s dst true)
  | .store owner idx val => unchanged do need owner; word idx; word val; pure s
  | .load dst src idx => unchanged do fresh dst; read src; word idx; pure (mark s dst true)
  | .byteLoad dst view idx _ => unchanged do fresh dst; read view; word idx; pure (mark s dst true)
  | .byteStore view idx val _ => unchanged do need view; word idx; word val; pure s
  | .openSpan dst src start count => unchanged do
    fresh dst; read src; word start; word count
    pure (s.set! dst (.borrowed src))
  | .openSlice dst src start count => unchanged do
    fresh dst; read src; word start; word count
    pure (s.set! dst (← borrowState d s dst src))
  | .borrowField dst src field => unchanged do
    fresh dst; read src; pure (s.set! dst (← borrowState d s dst src (some field)))
  | .borrowLocal dst src | .compactLast dst src => unchanged do
    fresh dst; read src; pure (s.set! dst (← borrowState d s dst src))
  | .borrowCell dst src idx => unchanged do
    fresh dst; read src; word idx; pure (s.set! dst (← borrowState d s dst src))
  | .readRef dst src => unchanged do fresh dst; read src; pure (mark s dst true)
  | .relateRefs _ dst a b => unchanged do fresh dst; read a; read b; pure (mark s dst true)
  | .reserve buf n | .shrinkTo buf n => unchanged do need buf; word n; pure s
  | .smask dst buf start => unchanged do
    fresh dst; read buf; word start; pure (mark s dst true)
  | .sfind dst buf start limit => unchanged do
    fresh dst; read buf; word start; word limit; pure (mark s dst true)
  | .len dst buf | .capacity dst buf | .slen dst buf | .scap dst buf => unchanged do
    fresh dst; read buf; pure (mark s dst true)
  | .put buf elem | .compactKeep buf elem => unchanged do need buf; need elem; pure (mark s elem false)
  | .take buf elem | .compactNext buf elem | .compactNextBack buf elem => unchanged do need buf; requireState d s elem false; pure (mark s elem true)
  | .exchange buf idx elem => unchanged do need buf; word idx; need elem; pure s
  | .swap buf left right => unchanged do need buf; word left; word right; pure s
  | .copyWithin buf first stop dest => unchanged do
    need buf; word first; word stop; word dest; pure s
  | .releaseEmpty src => unchanged do need src; pure (mark s src false)
  | .shas cells idx => unchanged do read cells; word idx; pure s
  | .sput cells idx elem => unchanged do need cells; word idx; need elem; pure (mark s elem false)
  | .stake cells idx elem => unchanged do
    need cells; word idx; requireState d s elem false; pure (mark s elem true)
  | .smove src fromIdx dst toIdx => unchanged do need src; word fromIdx; need dst; word toIdx; pure s
  | .hashRef dst key => unchanged do fresh dst; read key; pure (mark s dst true)
  | .hash dst key => unchanged do fresh dst; need key; pure (mark s dst true)
  | .equal a b => unchanged do need a; need b; pure s
  | .compareKeys dst a b => unchanged do fresh dst; need a; need b; pure (mark s dst true)
  | .call name _ args windows => do
    for w in windows do word w.start; word w.count
    let callee ← findProc p name
    let mut yes := s
    let mut no := s
    for (actual, formal) in args.zip callee.args do
      requireState d s actual formal.live
      if let some source := formal.loanFrom then
        let parent := args[← slotIndex callee source]!
        if let some nextView := formal.secondView then
          let second := args[← slotIndex callee nextView]!
          let slot := slotAt d actual
          let some firstName := slot.loanFrom | throw "paired actual must name both exact views"
          let some secondName := slot.secondView | throw "paired actual must name both exact views"
          unless (← slotIndex d firstName) == parent && (← slotIndex d secondName) == second do
            throw "paired position belongs to a different ordered pair of views"
          if formal.live then ScopedRecords.checkPair s[actual]! parent second
          available actual
          let held := SlotState.paired parent second
          yes := yes.set! actual (if callee.liveOnExit true formal then held else .vacant)
          no := no.set! actual (if callee.liveOnExit false formal then held else .vacant)
        else if (formal.ty.scopeRoot? p.records).isSome then
          let some root := (slotAt d actual).loanFrom | throw "scoped actual must name its view"
          unless (← slotIndex d root) == parent do throw "scoped record belongs to a different view"
          if formal.live then ScopedRecords.checkSource s[actual]! parent
          available actual
          yes := yes.set! actual (ScopedRecords.onExit parent (callee.liveOnExit true formal))
          no := no.set! actual (ScopedRecords.onExit parent (callee.liveOnExit false formal))
        else
          let others ← formal.otherOrigins.mapM fun n => do return args[← slotIndex callee n]!
          let state ← borrowState d s actual parent (otherSources := others)
          if callee.liveOnExit true formal then yes := yes.set! actual state
          if callee.liveOnExit false formal then no := no.set! actual state
      else if !formal.ty.isBorrowed then
        available actual
        yes := mark yes actual (callee.liveOnExit true formal)
        no := mark no actual (callee.liveOnExit false formal)
    return (yes, no)

/-- While a scoped value keeps a view slot live, the checker admits no edge
    that drops the slot, moves it in either direction, or opens a new slice into it. -/
theorem Check.held_view_excludes_transfer (p : Program) (d : Proc) (s : Array SlotState)
    (cursor root other : Nat) (start count : Arg)
    (held : s[cursor]? = some (ScopedRecords.onExit root true)) (next : Live × Live) :
    effect p d s (.drop root) ≠ .ok next ∧ effect p d s (.move root other) ≠ .ok next ∧
    effect p d s (.move other root) ≠ .ok next ∧ effect p d s (.openSlice root other start count) ≠ .ok next := by
  have retained := ScopedRecords.live_protects held
  cases hr : requireState d s root true <;> cases ho : requireState d s other true <;>
    cases lo : SlotState.hasLoan s other <;>
    simp [effect, hr, ho, retained, lo, bind, Except.bind, pure, Except.pure, throw]

private def checkReturn (d : Proc) (s : Live) (ok : Bool) : Result Unit := do
  let mut i := 0
  for arg in d.args do
    requireState d s i (d.liveOnExit ok arg)
    if let some name := arg.loanFrom then
      let expected ← declaredLoan d arg (← slotIndex d name)
      if d.liveOnExit ok arg && s[i]! != expected then
        throw s!"reference result '{arg.name}' must derive from '{String.intercalate "|" (name :: arg.otherOrigins)}'"
    i := i + 1
  for localSlot in d.locals do
    unless localSlot.ty.isScalar do requireState d s i false
    i := i + 1

private def joinDifferent (slots : Array Slot) (i : Nat) (old incoming : SlotState) : Result SlotState := do
  if let .borrowed parent _ := old then
    if incoming.origin? == some parent then return .borrowed parent
  let slot := slots[i]!
  if slot.ty matches .ref _ | .slice _ then
    if let some joined := old.joinReads? incoming slots.size then return joined
  unless slot.ty.isScalar do throw s!"different ownership states for '{slot.name}' at join"
  return .maybeScalar

/-- `none` means that the incoming state leaves the previous join unchanged. -/
private def joinLive (slots : Array Slot) (old incoming : Live) : Result (Option Live) := do
  let mut result := old
  let mut changed := false
  for i in [:slots.size] do
    let previous := old[i]!
    let next := incoming[i]!
    if previous != next then
      let joined ← joinDifferent slots i previous next
      if previous != joined then
        result := result.set! i joined
        changed := true
  return if changed then some result else none

/-- At a join, affine occupancy and exact scoped positions must agree. A
    shared reference or slice retains the union of its possible parents. -/
private partial def checkFlow (p : Program) (d : Proc) (code : Array Instr) : Result (Array (List Nat)) := do
  let slots := d.slots.toArray
  let entry : Live ← slots.mapM fun slot => do
    if !slot.live then return .vacant
    if let some root := slot.loanFrom then return ← declaredLoan d slot (← slotIndex d root)
    return .live
  let mut seen : Array (Option Live) := Array.replicate code.size none
  let mut work := [(0, entry)]
  let vacancies := VacantSuffix.analyze code
  while !work.isEmpty do
    let (pc, incoming) := work.head!
    work := work.tail!
    let loc := d.body[pc]!.location
    let mut s := incoming
    if let some old := seen[pc]! then
      let some joined ← atSource loc (joinLive slots old incoming) | continue
      s := joined
    seen := seen.set! pc (some s)
    match code[pc]! with
    | .ret ok => atSource loc (checkReturn d s ok)
    | .fault => pure ()
    | .jump dst => work := (dst, s) :: work
    | .step op yes no =>
      let (onYes, onNo) ← atSource loc (effect p d s op)
      -- A failed window preflight hasn't transferred any arguments. The shared
      -- refusal edge must admit both that state and the callee's declared exit.
      let onNo ← match op with
        | .call _ _ _ (_ :: _) => do
          let joined ← atSource loc ((joinLive slots s onNo).mapError
            (fun e => "window preflight and call refusal: " ++ e))
          pure (joined.getD s)
        | _ => pure onNo
      work := (yes, onYes) :: work
      if op.canTakeFailure && !vacancies.any (·.provesPut pc op) then
        -- Report an illegal propagated exit at its operation, not another site's shared return.
        if d.body[pc]!.words.getLast? == some refusalLabel then
          atSource loc ((checkReturn d onNo false).mapError fun e =>
            s!"{e} when '?' returns err from procedure '{d.name}'")
        work := (no, onNo) :: work
  -- At a fault, registers that were moved are vacant and must not be dropped.
  -- At a faulting call, the callee handles the transferred arguments itself.
  let owners := d.slots.zipIdx.reverse.filterMap fun (slot, i) =>
    if slot.ty.owns then some i else none
  return seen.map fun state => match state with
    | none => []
    | some live => owners.filter (fun i => live[i]!.present == some true)

/-- Use the source name bindings and checked program from the same check. -/
def withChecked (p : Program) (finish : ProcedureScope → Checked → α) : Result α := do
  -- A map's definition is its canonical loop, even for programmatic clients.
  let sources ← p.procs.mapM fun d => match d.byteMap with
    | some spec =>
      if d.floatFamily then pure d
      else pure (spec.elaborate d.name d.origin d.location d.isPrivate)
    | none => atSource d.location (ValueInputs.expand d)
  let (p, workers, authored) ← ExclusiveSlices.lower {p with procs := sources}
  let scope ← ProcedureScope.bind p.procs
  -- Generated names are fresh across every input declaration and call token.
  -- Expose only these private workers while resolving the synthesized bodies.
  let bodyCalls := {scope with publics := workers.foldl (fun names d => names.insert d.name d) scope.publics}
  let mut bodies := []
  for d in scope.procs do
    if d.floatFamily then
      for body in ← Check.floatImplementations scope d do bodies := body :: bodies
    else if let some spec := d.byteMap then
      let mapper ← atSource d.location (scope.resolve d.origin spec.mapper "map procedure")
      bodies := { d with byteMap := some { spec with mapper := mapper.name } } :: bodies
    else
      bodies := d :: bodies
  let p : Program := { p with procs := bodies.reverse }
  let records ← Check.checkDeclarations p
  let procs ← p.procs.mapM fun d => do
    if d.foreignSymbol.isSome then
      return { decl := d, code := #[], unwind := #[] : CheckedProc }
    let d ← ScalarInputs.expandLiterals d
    let sourceSize := d.body.size -- success cannot fall through into an appended refusal
    let d := expandRefusals d
    let body := ValueInputs.bodyScope d
    let mut code := #[]
    for h : pc in [:d.body.size] do
      let line := d.body[pc]
      code := code.push (← atSource line.location (resolveLine p bodyCalls body sourceSize pc line))
    let unwind ← checkFlow p body code
    pure { decl := d, code := code, unwind : CheckedProc }
  let checked : Checked := { records, procs }
  ScalarInputs.checkCalls checked p.procs
  finiteNativeInstantiations checked
  checkDisposal checked
  Parallel.check checked
  checkTables checked
  return finish (authored.getD scope) checked

/-- Check source programs before native specialization. Primitive move/failure
    semantics and explicitly declared foreign ABI/exit/no-unwind summaries
    are trusted; foreign declarations do not have a checked implementation. -/
def check (p : Program) : Result Checked := withChecked p fun _ checked => checked

end Vive.Values
