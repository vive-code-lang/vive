import Vive.SystemViewCheck
import Vive.Core.Check.PlaceState
import Vive.Core.ValueInputs
import Vive.Core.Check.ChildLoans
import Vive.Core.Check.Operands

/-! Ownership requirements and outgoing slot states for an instruction or return. -/
namespace Vive.Core

open Check

def SlotState.present : SlotState → Option Bool
  | .vacant => some false | .maybeScalar | .partitioned .. => none | _ => some true

abbrev Check.Live := Array SlotState

private def requireState (d : Proc) (s : Live) (i : Nat) (want : Bool) : Result Unit := do
  unless s[i]!.present == some want do
    let reason := if want then "is not definitely live (possibly moved, dropped, or uninitialized)" else "must be vacant"
    throw s!"'{(slotAt d i).name}' {reason}"

private def newValue (d : Proc) (s : Live) (i : Nat) : Result Unit := do
  unless (slotAt d i).canForget do requireState d s i false

private def readWord (d : Proc) (s : Live) : Arg → Result Unit
  | .lit _ => pure ()
  | .reg i => do expectTy (slotAt d i) .word; requireState d s i true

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

/-- A nested position retains the wrapper's exact view or its declared field
    projection. Both associations are checked before native code is emitted. -/
private def nestedPosition? (p : Program) (d : Proc) (s : Live) (wrapper root : Nat)
    (fields : List Nat) : Result (Option (Nat × Nat)) := do
  let [inner] := fields | return none
  let some childName := (slotAt d inner).loanFrom | return none
  let .named name _ := (slotAt d wrapper).ty | throw "expected scoped wrapper"
  let r ← findRecord p name
  let child ← slotIndex d childName
  if r.hasSameRootMember p.records then
    ScopedRecords.checkSource (.borrowed child) root
  else
    let some (index, _) := r.rootProjection? p.records | throw "expected scoped projection"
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

def Check.declaredLoan (d : Proc) (slot : Slot) (first : Nat) : Result SlotState := do
  if let some second := slot.secondView then return .paired first (← slotIndex d second)
  return .fromOrigins first (← slot.otherOrigins.mapM (slotIndex d))

def Check.effect (p : Program) (d : Proc) (s : Live) (op : Op) : Result (Live × Live) := do
  let read := fun i => requireState d s i true
  let available := fun i => do
    if SlotState.hasLoan s i then throw s!"'{(slotAt d i).name}' has a live read span or reference"
  let availableIn := fun (i : Nat) (windows : Option (List Nat)) => do
    match windows with
    | none => available i
    | some bounds =>
      unless ChildLoans.allows s i bounds do
        throw s!"'{(slotAt d i).name}' has a live read span or reference"
  let need := fun i => do read i; available i
  let word := readWord d s
  let fresh := fun i => do available i; newValue d s i
  -- A failed primitive leaves every slot untouched; calls use the declared error exit.
  let unchanged := fun (success : Result Live) => do return (← success, s)
  match op with
  | .boolEq a b => do read a; read b; return (s,s)
  | .host access => unchanged do
    access.reads.forM read
    if let some dst := access.destination then
      fresh dst
      return mark s dst true
    return s
  | .endLoans loans => unchanged do
    let rest := loans.foldl (fun live i => mark live i false) s
    for i in loans do
      unless i ≥ d.args.length && (slotAt d i).ty.isLoan do
        throw "only a local loan may end at its last use"
      if SlotState.hasLoan rest i then throw s!"'{(slotAt d i).name}' still has a live loan"
    pure rest
  | .clear src => unchanged do
    unless (slotAt d src).canForget do throw "clear requires a type that permits forgetting"
    available src
    pure (mark s src false)
  | .bank op =>
    match op with
    | .save _ value => unchanged do word value; pure s
    | .restore dst _ => unchanged do
      expectTy (slotAt d dst) .word; fresh dst; pure (mark s dst true)
    | .copy dst offset src start count => unchanged do
      expectTy (slotAt d dst) .owner; expectTy (slotAt d src) .owner
      need dst; read src; [offset,start,count].forM word; pure s
    | .views src body => unchanged do
      expectTy (slotAt d src) .owner; need src
      unless System.viewStructuralOK body do throw "overlapping or invalid child views"
      pure s
    | .cleanup => unchanged do
      let mut cleared := s
      for (slot,i) in d.slots.zipIdx do
        if !ValueInputs.retained d i && (slot.ty == .word || slot.ty == .owner) then
          available i
          cleared := mark cleared i false
      pure cleared
  | .protocol (.sendWord _ i) => unchanged do expectTy (slotAt d i) .word; word (.reg i); pure s
  | .protocol (.recvWord _ i) => unchanged do
    unless (slotAt d i).ty == .word do throw "channel receive requires a word destination"
    fresh i; pure (mark s i true)
  | .protocol _ | .choice | .joinStart => pure (s, s)
  | .scalar dst op => unchanged do fresh dst; op.inputs.forM read; pure (mark s dst true)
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
  | .inject dst _ fields => unchanged do
    fresh dst; fields.forM need
    let moved := fields.foldl (fun live i => mark live i false) s
    let target := slotAt d dst
    let some root := target.loanFrom | return mark moved dst true
    let parent ← slotIndex d root
    read parent
    for i in fields do
      let ty := (slotAt d i).ty
      if (ty.scopeRoot? p.records).isSome then
        ScopedRecords.checkSource s[i]! parent
      else if ty.isLoan then
        unless CoveredBy.accepts s [parent] i do throw s!"variant payload must derive from '{root}'"
    return moved.set! dst (.borrowed parent)
  | .caseOf src _ fields true => unchanged do
    read src; fields.forM fresh
    fields.foldlM (init := s) fun live i => do return live.set! i (← borrowState d s i src)
  | .caseOf src _ fields false => unchanged do
    need src; fields.forM fresh
    let mut opened := mark s src false
    for i in fields do
      let f := slotAt d i
      if f.ty.isLoan || (f.ty.scopeRoot? p.records).isSome then
        let some root := (slotAt d src).loanFrom | throw "a borrowed case needs an anchored variant"
        let parent ← slotIndex d root
        ScopedRecords.checkSource s[src]! parent
        if (f.ty.scopeRoot? p.records).isSome then
          unless f.loanFrom == some root do throw "a stored position must retain its exact view"
        opened := opened.set! i (← borrowState d s i parent)
      else opened := mark opened i true
    return opened
  | .openWindow dst src first size => unchanged do
    fresh dst; read src; word first; word size
    if (slotAt d dst).ty == .mutbytes then available src
    pure (s.set! dst (← borrowState d s dst src))
  | .pack dst fields => unchanged do
    let inplace := partition (slotAt d) dst fields
    if inplace then
      unless s[dst]! matches .partitioned .. do newValue d s dst
      fields.forM read
    else
      fresh dst; fields.forM need
    let moved := fields.foldl (fun a i => mark a i false) (mark s dst false)
    if let some root := (slotAt d dst).loanFrom then
      let parent ← slotIndex d root
      read parent
      let restored := inplace && (s[dst]! matches .partitioned ..)
      if !restored && (slotAt d dst).ty.scopeRoot? p.records == some .mutbytes && SlotState.hasLoan moved parent then
        throw "mutable record position requires sole access to its descriptor"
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
    let inplace := partition (slotAt d) src fields
    if inplace then
      read src; fields.forM (newValue d s)
    else
      need src; fields.forM fresh
    let mut state := mark s src false
    if inplace then
      if let .named n _ := (slotAt d src).ty then
        let r ← findRecord p n
        if r.isResource || r.isScoped then
          state := state.set! src (.partitioned ((List.range s.size).filter (s[src]!.retains ·)) r.isResource)
    let opened := fields.foldl (fun a i => mark a i true) state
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
  | .byteLoad dst view idx _ | .octetLoad dst view idx _ => unchanged do fresh dst; read view; word idx; pure (mark s dst true)
  | .byteStore view idx val _ => unchanged do need view; word idx; word val; pure s
  | .openSpan dst src start count => unchanged do
    fresh dst; read src; word start; word count
    pure (s.set! dst (.borrowed src))
  | .openSlice dst src start count => unchanged do
    fresh dst; read src; word start; word count
    if (slotAt d dst).loanFrom.isNone then
      if let some first := ChildLoans.window? d src start count then
        return s.set! dst (.child src first)
    pure (s.set! dst (← borrowState d s dst src))
  | .borrow dst src path => unchanged do
    fresh dst; read src; pure (s.set! dst (← borrowState d s dst src path.fieldsRev.getLast?))
  | .compactLast dst src => unchanged do
    fresh dst; read src; pure (s.set! dst (← borrowState d s dst src))
  | .borrowCell dst src idx => unchanged do
    fresh dst; read src; word idx; pure (s.set! dst (← borrowState d s dst src))
  | .relateRefs _ dst a b | .equalWordSlices dst a b | .octetFind dst a b _ => unchanged do
    fresh dst; read a; read b; pure (mark s dst true)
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
  | .extendWithin buf first stop => unchanged do
    need buf; word first; word stop; pure s
  | .reverseRange buf start count => unchanged do
    read buf; availableIn buf ((ChildLoans.window? d buf start count).map List.singleton)
    word start; word count; pure s
  | .copyFromSlice buf first stop src => unchanged do
    need buf; word first; word stop; read src; pure s
  | .appendSlice buf src => unchanged do need buf; read src; pure s
  | .releaseEmpty src => unchanged do need src; pure (mark s src false)
  | .shas cells idx => unchanged do read cells; word idx; pure s
  | .sput cells idx elem => unchanged do need cells; word idx; need elem; pure (mark s elem false)
  | .stake cells idx elem => unchanged do
    need cells; word idx; requireState d s elem false; pure (mark s elem true)
  | .smove src fromIdx dst toIdx => unchanged do need src; word fromIdx; need dst; word toIdx; pure s
  | .smoveWithin table a b c | .srotate table a b c => unchanged do need table; word a; word b; word c; pure s
  | .hashRef dst key => unchanged do fresh dst; read key; pure (mark s dst true)
  | .hash dst key => unchanged do fresh dst; need key; pure (mark s dst true)
  | .equal a b => unchanged do need a; need b; pure s
  | .compareKeys dst a b => unchanged do fresh dst; need a; need b; pure (mark s dst true)
  | .call name _ args windows => do
    for w in windows do word w.start; word w.count
    let callee ← findProc p name
    let bindings := args.zip callee.args
    let mut yes := s
    let mut no := s
    for (actual, formal) in bindings do
      requireState d s actual formal.live
      if formal.ty == .mutbytes && SlotState.hasLoan s actual then
        let passed := bindings.filterMap fun (i, arg) =>
          if arg.live && arg.ty.scopeRoot? p.records == some .mutbytes then some i else none
        unless ScopedRecords.coversMutableLoans s actual passed do
          throw "mutable byte call would bypass a live record position"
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
        if callee.args.head?.any (·.name == formal.name) then
          availableIn actual (ChildLoans.callWindows? d callee args)
        else available actual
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

/--Any nested path of live word views keeps its owner unavailable for a
    write, transfer or drop. The guard is the ordinary machine admission
    used before a checked call or either arm of a join. -/
theorem Check.borrowed_word_backing (p : Program) (d : Proc) (s : Check.Live)
    (root child other : Nat) (path : BorrowPath s root child) (index value : Arg)
    (edges : Check.Live × Check.Live) :
    Check.effect p d s (.store root index value) ≠ .ok edges ∧
    Check.effect p d s (.move root other) ≠ .ok edges ∧
    Check.effect p d s (.drop root) ≠ .ok edges := by
  have held := path.protects_root
  cases read : requireState d s root true <;>
    simp [Check.effect, read, held, bind, Except.bind, pure, Except.pure, throw]

/-- A retained buffer cannot be reserved, have an element replaced, or receive a
    copy from a read-only slice. The retaining slot can have several possible origins. -/
theorem Check.retained_buffer_excludes_writes (p : Program) (d : Proc) (s : Live)
    (holder root source item : Nat) (state : SlotState) (found : s[holder]? = some state)
    (ownsLoan : state.retains root = true) (first stop : Arg) (edges : Live × Live) :
    effect p d s (.reserve root stop) ≠ .ok edges ∧
    effect p d s (.exchange root first item) ≠ .ok edges ∧
    effect p d s (.copyFromSlice root first stop source) ≠ .ok edges := by
  have held : SlotState.hasLoan s root = true :=
    Array.any_eq_true'.mpr ⟨state, Array.mem_of_getElem? found, ownsLoan⟩
  cases ready : requireState d s root true <;>
    simp [effect, ready, held, bind, Except.bind, pure, Except.pure, throw]

def Check.checkReturn (d : Proc) (s : Live) (ok : Bool) : Result Unit := do
  let mut i := 0
  for arg in d.args do
    requireState d s i (d.liveOnExit ok arg)
    if let some name := arg.loanFrom then
      let expected ← declaredLoan d arg (← slotIndex d name)
      if d.liveOnExit ok arg && s[i]! != expected then
        throw s!"reference result '{arg.name}' must derive from '{String.intercalate "|" (name :: arg.otherOrigins)}'"
    i := i + 1
  for localSlot in d.locals do
    unless localSlot.canForget || localSlot.byteSource.isSome do requireState d s i false
    i := i + 1

end Vive.Core
