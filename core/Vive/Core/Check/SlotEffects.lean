import Vive.Core.Requirements.Structural
import Vive.SystemViewCheck
import Vive.Core.Check.PlaceState
import Vive.Core.Loans.Homes
import Vive.Core.ValueInputs
import Vive.Core.Check.ChildLoans
import Vive.Core.Check.Operands

/-! Ownership requirements and outgoing slot states for an instruction or return. -/
namespace Vive.Core

open Check

def SlotState.present : SlotState → Option Bool
  | .vacant => some false | .maybeScalar | .partitioned .. => none | _ => some true

abbrev Check.Live := Array SlotState

def Check.requireState (d : Proc) (s : Live) (i : Nat) (want : Bool) : Result Unit := do
  unless s[i]!.present == some want do
    let reason := if want then "is not definitely live (possibly moved, dropped, or uninitialized)" else "must be vacant"
    throw s!"'{(slotAt d i).name}' {reason}"

theorem Check.requireState_iff : requireState d s i want = .ok () ↔ s[i]!.present = some want := by
  unfold requireState
  split <;> simp_all [pure,Except.pure]

/-- A matched position can name a descriptor projected from another
    product. Opening the position requires that descriptor in its
    active slot, even when the enclosing product has been rejoined. -/
def Check.readOpening (d : Proc) (s : Live) (i : Nat) : Result Unit := do
  requireState d s i true
  if let .loan roots := s[i]! then
    roots.roots.forM fun parent => requireState d s parent true

theorem Check.readOpening_source (ok : readOpening d s i = .ok u) : requireState d s i true = .ok () := by
  obtain ⟨_,yes,_⟩ := Result.bind_ok ok
  exact yes

def Check.newValue (d : Proc) (slot : Nat → Slot) (s : Live) (i : Nat) : Result Unit := do
  unless (slot i).canForget do requireState d s i false

def Check.readWord (d : Proc) (slot : Nat → Slot) (s : Live) : Arg → Result Unit
  | .lit _ => pure ()
  | .reg i => do expectTy (slot i) .word; requireState d s i true

def Check.mark (s : Live) (i : Nat) (live : Bool) : Live := s.set! i (if live then .live else .vacant)

@[simp] private theorem mark_size (s : Live) (i : Nat) (live : Bool) :
    (mark s i live).size = s.size := by simp [mark,Array.set!]

/-- Straight-line scalar assignments often leave occupancy unchanged. Share
    that state with the predecessor instead of copying the entire frame. -/
private def updateMark (s : Live) (i : Nat) (live : Bool) : Live :=
  let value := if live then SlotState.live else .vacant
  if h : i < s.size then
    if s[i] == value then s else s.set i value h
  else s.set! i value

@[csimp] private theorem mark_eq_update : mark = updateMark := by
  funext s i live
  let v := if live then SlotState.live else .vacant
  change s.set! i v = if h : i < s.size then (if s[i] == v then s else s.set i v h) else s.set! i v
  by_cases h : i < s.size
  · simp only [dif_pos h]
    split
    · rename_i same
      rw [← beq_iff_eq.mp same]
      simp [Array.set!, Array.setIfInBounds, h]
    · simp [Array.set!, Array.setIfInBounds, h]
  · simp [h]

def Check.declaredLoan (d : Proc) (origins : LoanOrigin String) : Result (LoanOrigin Nat (Option Nat)) :=
  origins.mapM (slotIndex d) (fun _ => none)

def Check.borrowState (scope : TransferScope) (s : Live) (dst src : Nat) (field : Option Nat := none)
    (otherSources : List Nat := []) : Result SlotState := do
  let d := scope.decl
  let slot := slotAt d dst
  let some declared := slot.origins | return .fromOrigins src otherSources field
  let origins ← declaredLoan d declared
  let homes := WindowHomes.ofSlots scope.slot scope.program.records
  unless (src :: otherSources).all (homes.accepts slot.ty.isWindow s origins.roots) do
    throw s!"reference result '{slot.name}' must derive from '{String.intercalate "|" declared.roots}'"
  -- Preserve the *immediate* descriptor while it is live. The declared
  -- root establishes where this result may escape, but lending through
  -- a temporary must also suspend the temporary until its last use.
  if slot.ty.isWindow then return .fromOrigins src otherSources
  return .loan origins

/-- A nested position retains the wrapper's exact view or its declared field
    projection. Both associations are checked before native code is emitted. -/
def Check.nestedPositions (p : Program) (d : Proc) (s : Live) (wrapper root : Nat)
    (fields : List Nat) : Result (List (Nat × Nat)) := do
  -- An ordinary payload has no scope origin. This also avoids resolving
  -- the record for the common case of a plain anchored position.
  let members := fields.filter fun i => (slotAt d i).origins.isSome && !(slotAt d i).ty.isLoan
  if members.isEmpty then return []
  let .named name _ := (slotAt d wrapper).ty | throw "expected scoped wrapper"
  let r ← findRecord p name
  members.mapM fun inner => do
    let some childName := (slotAt d inner).exactRoot? | throw "nested position must name its exact view"
    let child ← slotIndex d childName
    if r.anchorField.isNone then ScopedRecords.checkSource (.borrowed child) root
    else
      let some (index, _) := r.rootProjection? p.records | throw "expected scoped projection"
      ScopedRecords.checkField s[child]! root index
    return (inner, child)

/-- The descriptor of a position must survive the transfer of its fields. -/
def Check.moveFields (s : Live) (dst : Nat) (fields : List Nat) :=
  fields.foldl (fun a i => mark a i false) (mark s dst false)

/-- Constructing a record or variant on a mutable descriptor needs sole access.
    Rejoining a partition restores the position in its own home. -/
def Check.requireParent (scope : TransferScope) (moved : Live) (dst parent : Nat) (restored : Bool) : Result Unit := do
  requireState scope.decl moved parent true
  if !restored && (scope.slot dst).ty.mutablePosition scope.program.records &&
      !ScopedRecords.canPackMutable moved scope.slot dst parent then
    throw "mutable record position requires sole access to its descriptor"

/-- A payload may borrow through an intermediate projection. Every path
    must reach the one view that remains live when this value changes hands. -/
def Check.checkPayloads (scope : TransferScope) (s : Live) (root : Nat) (fields : List Nat)
    (kind : String) : Result Unit := do
  for i in fields do
    if (scope.slot i).ty.isLoan && !CoveredBy.accepts (fun i => (scope.slot i).ty.isLoan) s [root] i then
      throw s!"{kind} payload must derive from '{(scope.slot root).name}'"

/-- A view is named by a field actually present in the payload. -/
@[inline] def Check.pairedField? (d : Proc) (fields : List Nat) (i : Nat) : Option (Nat × String) := do
  let member ← fields[i]?
  return (member, ← (slotAt d member).exactRoot?)

/-- Packing and unpacking route each nested position through its own declared
    view. The order comes from the two named fields, not their nominal types. -/
def Check.pairedMembers (p : Program) (d : Proc) (wrapper left right : Nat)
    (fields : List Nat) : Result (List (Nat × Nat)) := do
  let .named name _ := (slotAt d wrapper).ty | throw "expected paired record"
  let some roles := (← findRecord p name).productBindings left right | throw "expected paired fields"
  roles.mapM fun (i,root) => do
    let some (member,view) := pairedField? d fields i | throw "paired field must name its exact view"
    unless (← slotIndex d view) == root do throw "paired field belongs to a different view"
    return (member,root)

/-- Open the payload fields and retain an owning or scoped partition
    in its original home when the fields occupy that home's places. -/
def Check.openPayload (scope : TransferScope) (s : Live) (src : Nat) (fields : List Nat) (inplace : Bool) :
    Result Live := do
  let slot := scope.slot
  let p := scope.program
  let mut state := mark s src false
  if inplace then
    if let .named n _ := (slot src).ty then
      let r ← findRecord p n
      if keepsOwner r || r.isScoped then
        state := state.set! src (.partitioned ((List.range s.size).filter (s[src]!.retains ·)) (keepsOwner r))
  return fields.foldl (fun a i => mark a i true) state

/-- Establish the retained origins of positions and borrowed fields. -/
def Check.openPositions (scope : TransferScope) (s opened : Live) (src : Nat) (fields : List Nat) :
    Result Live := do
  let slot := scope.slot
  let p := scope.program
  let d := scope.decl
  if let some named := (slot src).origins then
    let origins ← declaredLoan d named
    let parent := origins.first
    if let .product _ second := origins then
      ScopedRecords.checkPair s[src]! parent second
      let bindings ← pairedMembers p d src parent second fields
      return bindings.foldl (fun held (member,root) => held.set! member (.borrowed root)) opened
    let nested ← nestedPositions p d s src parent fields
    let borrowed := fields.filter fun i => (slot i).ty.isLoan
    unless nested.isEmpty && borrowed.isEmpty do ScopedRecords.checkSource s[src]! parent
    let opened := nested.foldl (fun live (inner,child) => live.set! inner (.borrowed child)) opened
    return ← borrowed.foldlM (init := opened) fun live i => do return live.set! i (← borrowState scope s i parent)
  pure opened

/-- Resolve a formal origin into the caller's argument slots. -/
def Check.actualRoots (d : Proc) (args : List Nat) (ns : LoanOrigin String) :
    Result (LoanOrigin Nat (Option Nat)) :=
  ns.mapM (fun n => do return args[← slotIndex d n]!) (fun _ => none)

/-- A scoped position retains exactly its named view. A returned
    reference may lend through an intermediate descriptor. -/
@[inline] def Check.callLoan (scope : TransferScope) (s : Live) (available : Nat → Result Unit)
    (callee : Proc) (args : List Nat) (actual : Nat) (formal : Slot) (named : LoanOrigin String) : Result SlotState := do
  let origins ← actualRoots callee args named
  let parent := origins.first
  if (formal.ty.scopedRoots? scope.program.records).isNone then
    return ← borrowState scope s actual parent (otherSources := origins.roots.tail)
  let some actualRoots := (scope.slot actual).origins | throw "scoped actual must name its view"
  let actualOrigins ← declaredLoan scope.decl actualRoots
  if actualOrigins != origins then
    throw (if origins matches .product .. then "paired position belongs to a different ordered pair of views"
           else "scoped record belongs to a different view")
  if formal.live then
    match origins with
    | .product a b => ScopedRecords.checkPair s[actual]! a b
    | _ => ScopedRecords.checkSource s[actual]! parent
  available actual
  return .loan origins

@[inline] def Check.mutableLoans (scope : TransferScope) (pc : Nat) (s : Live)
    (bindings : List (Nat × Slot)) (actual : Nat) (formal : Slot) : Result Unit := do
  if formal.ty.byteCarrier == .mutbytes && SlotState.hasLoan s actual then
    let passed := bindings.filterMap fun (i,arg) =>
      if arg.live && arg.ty.mutablePosition scope.program.records then some i else none
    unless ScopedRecords.coversMutableLoans s actual passed.contains do
      throw (s!"mutable byte call would bypass a live record position on '{(scope.slot actual).name}'" ++
        scope.loanNote pc s (fun j st => st.retains actual && !passed.contains j))

def Check.transfer (scope : TransferScope) (pc : Nat) (held : Nat → Bool) (s : Live) (op : Op) : Result (Live × Live) := do
  let p := scope.program
  let d := scope.decl
  let slot := scope.slot
  let read := fun i => requireState d s i true
  let conflict := fun i blocks =>
    s!"'{(slot i).name}' has a live read span or reference" ++ scope.loanNote pc s (fun _ st => blocks st)
  let available := fun i => do
    if held i then throw (conflict i (·.retains i))
  let availableIn := fun (i : Nat) (windows : Option (List Nat)) => do
    match windows with
    | none => available i
    | some bounds =>
      unless ChildLoans.allows s i bounds do
        throw (conflict i (ChildLoans.conflicts i bounds))
  let need := fun i => do read i; available i
  let openValue := fun i => do readOpening d s i; available i
  let word := readWord d slot s
  let fresh := fun i => do available i; newValue d slot s i
  -- A failed primitive leaves every slot untouched; calls use the declared error exit.
  let unchanged := fun (success : Result Live) => do return (← success, s)
  match op with
  | .boolEq a b => do read a; read b; return (s,s)
  | .host access => unchanged do
    access.reads.forM read
    if let some dst := access.destination then
      fresh dst
      if let .shareBytes _ src := access then
        return s.set! dst (← borrowState scope s dst src)
      if let .table _ home rows := access then
        available home
        return s.set! dst (← borrowState scope s dst home none rows)
      if let .get _ src _ := access then
        if (slot dst).ty == .bytes then return s.set! dst (← borrowState scope s dst src)
      return mark s dst true
    return s
  | .lendOctets dst src => unchanged do
    fresh dst; read src
    if (slot dst).ty.byteCarrier == .mutbytes then available src
    pure (s.set! dst (← borrowState scope s dst src))
  | .object (.lend dst src ..) => unchanged do
    fresh dst; read src
    if (slot dst).ty.isExclusiveView then available src
    pure (s.set! dst (← borrowState scope s dst src))
  | .returnOctets view root _ | .object (.restore root view ..) =>
    unless s[view]! == .borrowed root do
      throw s!"'{(slot view).name}' must hold the storage loan of '{(slot root).name}'"
    read root
    return (s,s)
  | .endLoans loans => unchanged do
    let rest := loans.foldl (fun live i => mark live i false) s
    let arity := d.args.length
    let retained := SlotState.loanRoots rest loans
    for i in loans do
      unless i ≥ arity && (slot i).ty.isLoan do
        throw "only a local loan may end at its last use"
      if retained.contains i then
        throw (s!"'{(slot i).name}' still has a live loan" ++ scope.loanNote pc rest (fun _ st => st.retains i))
    pure rest
  | .clear src => unchanged do
    unless (slot src).canForget do throw "clear requires a type that permits forgetting"
    available src
    pure (mark s src false)
  | .bank op =>
    match op with
    | .save _ value => unchanged do word value; pure s
    | .restore dst _ => unchanged do
      expectTy (slot dst) .word; fresh dst; pure (mark s dst true)
    | .copy dst offset src start count => unchanged do
      expectTy (slot dst) .owner; expectTy (slot src) .owner
      need dst; read src; [offset,start,count].forM word; pure s
    | .views src body => unchanged do
      expectTy (slot src) .owner; need src
      unless System.viewStructuralOK body do throw "overlapping or invalid child views"
      pure s
    | .cleanup => unchanged do
      let mut cleared := s
      for (slot,i) in d.slots.zipIdx do
        if !ValueInputs.retained d i && (slot.ty == .word || slot.ty == .owner) then
          available i
          cleared := mark cleared i false
      pure cleared
  | .protocol (.sendWord _ i) => unchanged do expectTy (slot i) .word; word (.reg i); pure s
  | .protocol (.recvWord _ i) => unchanged do
    unless (slot i).ty == .word do throw "channel receive requires a word destination"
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
    if let some named := (slot dst).origins then
      let origins ← declaredLoan d named
      match origins with
      | .product a b => ScopedRecords.checkPair s[src]! a b
      | _ => ScopedRecords.checkSource s[src]! origins.first
      return moved.set! dst (.loan origins)
    return mark moved dst true
  | .compactClose dst src => unchanged do need src; fresh dst; pure (mark (mark s src false) dst true)
  | .compactOpen dst src start => unchanged do
    need src; fresh dst; word start; pure (mark (mark s src false) dst true)
  | .drop i => unchanged do need i; pure (mark s i false)
  | .inject dst _ fields => unchanged do
    fresh dst; fields.forM need
    let moved := moveFields s dst fields
    let target := slot dst
    let some root := target.exactRoot? | return mark moved dst true
    let parent ← slotIndex d root
    requireParent scope moved dst parent false
    for i in fields do
      let ty := (slot i).ty
      if (ty.scopeRoot? p.records).isSome then
        ScopedRecords.checkSource s[i]! parent
    checkPayloads scope s parent fields "variant"
    return moved.set! dst (.borrowed parent)
  | .caseOf src _ fields true => unchanged do
    read src; fields.forM fresh
    fields.foldlM (init := s) fun live i => do return live.set! i (← borrowState scope s i src)
  | .caseOf src _ fields false => unchanged do
    openValue src; fields.forM fresh
    let mut opened := mark s src false
    for i in fields do
      let f := slot i
      if f.ty.isLoan || (f.ty.scopeRoot? p.records).isSome then
        let some root := (slot src).exactRoot? | throw "a borrowed case needs an anchored variant"
        let parent ← slotIndex d root
        ScopedRecords.checkSource s[src]! parent
        if (f.ty.scopeRoot? p.records).isSome then
          unless f.exactRoot? == some root do throw "a stored position must retain its exact view"
        opened := opened.set! i (← borrowState scope s i parent)
      else opened := mark opened i true
    return opened
  | .destination (.prepare dst n) => unchanged do
    fresh dst; word n
    return mark s dst true
  | .destination (.claim dst view idx) => unchanged do
    fresh dst; read view; word idx
    return s.set! dst (.borrowed view)
  | .destination (.fill view ticket item) => unchanged do
    read view; need ticket; need item
    ScopedRecords.checkSource s[ticket]! view
    return mark (mark s ticket false) item false
  | .destination (.cancel view ticket) => unchanged do
    read view; need ticket
    ScopedRecords.checkSource s[ticket]! view
    return mark s ticket false
  | .destination (.finish dst pool) => unchanged do
    need pool; fresh dst
    return mark (mark s pool false) dst true
  | .object (.beginPrefix dst _) => unchanged do fresh dst; pure (mark s dst true)
  | .object (.openPrefix dst src _) | .object (.closePrefix dst src _) => unchanged do
    need src
    fresh dst
    pure (mark (mark s src false) dst true)
  | .object (.fill dst elem _) => unchanged do fresh dst; read elem; pure (mark s dst true)
  | .object (.read dst view idx _) => unchanged do fresh dst; read view; word idx; pure (mark s dst true)
  | .object (.write view idx src _) => unchanged do need view; word idx; read src; pure s
  | .object (.project dst src index _) => unchanged do
    fresh dst; read src; word index
    if (slot dst).ty.isExclusiveView then available src
    pure (s.set! dst (← borrowState scope s dst src))
  | .object (.view dst src first count _) => unchanged do
    fresh dst; read src; word first; word count
    if (slot dst).ty.isExclusiveView then available src
    pure (s.set! dst (← borrowState scope s dst src))
  | .openWindow ⟨dst,src,first,size,series⟩ => unchanged do
    fresh dst; read src; word first; word size
    if let some grid := series then
      word grid.pitch
      word grid.rows
      word grid.index
    if (slot dst).ty.byteCarrier == .mutbytes then available src
    pure (s.set! dst (← borrowState scope s dst src))
  | .pack dst fields => unchanged do
    let inplace := partition (slot) dst fields
    if inplace then
      unless s[dst]! matches .partitioned .. do newValue d slot s dst
      fields.forM read
    else
      fresh dst; fields.forM need
    let moved := moveFields s dst fields
    if let some named := (slot dst).origins then
      let origins ← declaredLoan d named
      let parent := origins.first
      let restored := inplace && (s[dst]! matches .partitioned ..)
      requireParent scope moved dst parent restored
      if let .product _ second := origins then
        requireState d moved second true
        for (member,root) in ← pairedMembers p d dst parent second fields do
          ScopedRecords.checkSource s[member]! root
        return moved.set! dst (.paired parent second)
      checkPayloads scope s parent fields "record"
      for (inner, child) in ← nestedPositions p d s dst parent fields do
        ScopedRecords.checkSource s[inner]! child
      pure (moved.set! dst (.borrowed parent))
    else pure (mark moved dst true)
  | .unpack src fields => unchanged do
    let inplace := partition (slot) src fields
    if inplace then
      readOpening d s src; fields.forM (newValue d slot s)
    else
      openValue src; fields.forM fresh
    let opened ← openPayload scope s src fields inplace
    openPositions scope s opened src fields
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
    if (slot dst).origins.isNone then
      if let some first := ChildLoans.window? d src start count then
        return s.set! dst (.child src first)
    pure (s.set! dst (← borrowState scope s dst src))
  | .borrow dst src path => unchanged do
    fresh dst; read src; pure (s.set! dst (← borrowState scope s dst src path.fieldsRev.getLast?))
  | .compactLast dst src => unchanged do
    fresh dst; read src; pure (s.set! dst (← borrowState scope s dst src))
  | .borrowCell dst src idx => unchanged do
    fresh dst; read src; word idx; pure (s.set! dst (← borrowState scope s dst src))
  | .relateRefs _ dst a b | .equalViews dst a b | .octetFind dst a b _ => unchanged do
    fresh dst; read a; read b; pure (mark s dst true)
  | .reserve buf n | .shrinkTo buf n => unchanged do need buf; word n; pure s
  | .smask dst buf start => unchanged do
    fresh dst; read buf; word start; pure (mark s dst true)
  | .sfind dst buf start limit => unchanged do
    fresh dst; read buf; word start; word limit; pure (mark s dst true)
  | .len dst buf | .capacity dst buf | .slen dst buf | .scap dst buf => unchanged do
    fresh dst; read buf; pure (mark s dst true)
  | .object (.pushPrefix buf elem _) | .put buf elem | .compactKeep buf elem => unchanged do need buf; need elem; pure (mark s elem false)
  | .object (.popPrefix buf elem) | .take buf elem | .compactNext buf elem | .compactNextBack buf elem => unchanged do
    need buf; available elem; requireState d s elem false; pure (mark s elem true)
  | .cellNew dst src | .cellTake src dst | .cellStorage dst src _ => unchanged do
    need src
    fresh dst
    pure (mark (mark s src false) dst true)
  | .exchange buf idx elem | .exchangeField buf idx _ elem => unchanged do need buf; word idx; need elem; pure s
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
    need cells; word idx; available elem; requireState d s elem false; pure (mark s elem true)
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
    let success := callee.exitNames true
    let refusal := callee.exitNames false
    let mut yes := s
    let mut no := s
    for (actual, formal) in bindings do
      requireState d s actual formal.live
      mutableLoans scope pc s bindings actual formal
      if let some named := formal.origins then
        let held ← callLoan scope s available callee args actual formal named
        yes := if success.contains formal.name then yes.set! actual held else mark yes actual false
        no := if refusal.contains formal.name then no.set! actual held else mark no actual false
      else if !formal.ty.isBorrowed then
        if callee.args.head?.any (·.name == formal.name) then
          availableIn actual (ChildLoans.callWindows? d callee args)
        else available actual
        yes := mark yes actual (success.contains formal.name)
        no := mark no actual (refusal.contains formal.name)
    return (yes, no)

def Check.effect (p : Program) (d : Proc) (s : Live) (op : Op) :=
  transfer {program := p, decl := d, slot := slotAt d} 0 (SlotState.hasLoan s) s op

def Check.checkReturnOrigin (d : Proc) (s : Live) (ok : Bool) (i : Nat) (arg : Slot) (records : List Record) : Result Unit := do
  if let some named := arg.origins then
    let expected ← declaredLoan d named
    if d.liveOnExit ok arg && s[i]! != .loan expected then
      let homes := WindowHomes.ofSlots (slotAt d) records
      if arg.ty.isWindow && homes.accepts arg.ty.isWindow s expected.roots i then
        for j in s[i]!.parents do
          let parent := slotAt d j
          if parent.ty.isExclusiveView && parent.origins.isSome then
            throw s!"result '{arg.name}' still borrows mutable result '{parent.name}'"
      else
        throw s!"reference result '{arg.name}' must derive from '{String.intercalate "|" named.roots}'"

/-- Local positions that must be vacant on either return, in declaration order. -/
def Check.returnLocals (d : Proc) : List Nat :=
  d.locals.zipIdx.filterMap fun (slot,j) =>
    if slot.canForget || slot.byteSource.isSome then none else some j

structure Check.ReturnPlan where
  locals : List Nat
  yes : Thunk (List (Slot × Bool))
  no : Thunk (List (Slot × Bool))

/-- The expected state of each formal is the same at every use of
    an exit. Only prepare an exit when the checker reaches it. -/
def Check.returnPlan (d : Proc) : ReturnPlan :=
  let states := fun ok => Thunk.mk fun _ =>
    let names := d.exitNames ok
    d.args.map fun a => (a,names.contains a.name)
  ⟨returnLocals d,states true,states false⟩

def Check.ReturnPlan.formals (plan : ReturnPlan) (ok : Bool) :=
  (if ok then plan.yes else plan.no).get

theorem Check.returnPlan_formals (d : Proc) (ok : Bool) :
    (returnPlan d).formals ok = d.args.map fun a => (a,d.liveOnExit ok a) := by
  simp only [returnPlan,ReturnPlan.formals,Proc.exitNames_contains]
  cases ok <;> rfl

def Check.checkReturn (d : Proc) (s : Live) (ok : Bool) (records : List Record := [])
    (plan : {p : ReturnPlan // p = returnPlan d} := ⟨_,rfl⟩) : Result Unit := do
  let mut i := 0
  for (arg,want) in plan.val.formals ok do
    requireState d s i want
    checkReturnOrigin d s ok i arg records
    i := i + 1
  for j in plan.val.locals do requireState d s (i+j) false

end Vive.Core
