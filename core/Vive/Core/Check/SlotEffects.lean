-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Loans.Projection
import Vive.SystemViewCheck
import Vive.Core.Check.Positions
import Vive.Core.IR.ExitMasks
import Vive.Core.Check.Operands
import Vive.Core.ValueInputs.Cleanup
import Vive.Core.Check.ChildLoans

/-! Ownership requirements and outgoing slot states for an instruction. -/
namespace Vive.Core.Check

def readWord (d : Proc) (slot : Nat → Slot) (s : Live) : Arg → Result Unit
  | .lit _ => pure ()
  | .reg i => do expectTy (slot i) .word; requireState d s i true

section

variable (scope : TransferScope) (pc : Nat) (held : Nat → Bool) (s : Live)

/-- Keep the loan diagnostic out of the per-instruction dispatch. -/
@[noinline] private def loanConflict (i : Nat) (blocks : SlotState → Bool) : String :=
  let loan := scope.blockingLoan? pc s (fun _ st => blocks st)
  let owner := (scope.slot i).name
  let name := match loan with
    | some (.child _ first,_) => (scope.decl.sourceSlots.lookup (scope.slot first).name).getD owner
    | _ => owner
  s!"'{name}' has a live read span or reference" ++ (loan.map Prod.snd).getD ""

def requireAvailable (i : Nat) : Result Unit := do
  if held i then throw (loanConflict scope pc s i (·.retains i))

def requireField (i : Nat) (r : FieldRange) : Result Unit := do
  if held i && !r.available s i then throw (loanConflict scope pc s i fun slot => slot.retains i && !slot.apart r)

/-- Moving or mutating a value requires exclusive access to the live slot. -/
def requireExclusive (i : Nat) : Result Unit := do
  requireState scope.decl s i true
  requireAvailable scope pc held s i

/-- A write can replace a forgettable value, but must respect any live loans. -/
def requireFresh (i : Nat) : Result Unit := do
  requireAvailable scope pc held s i
  newValue scope.decl scope.slot s i

end

def transfer (scope : TransferScope) (pc : Nat) (held : Nat → Bool) (s : Live) (op : Op) : Result (Live × Live) := do
  let p := scope.program
  let d := scope.decl
  let slot := scope.slot
  let read := fun i => requireState d s i true
  let available := requireAvailable scope pc held s
  let availableIn := fun (i : Nat) (windows : Option (List Nat)) => do
    match windows with
    | none => available i
    | some bounds =>
      unless ChildLoans.allows s i bounds do
        throw (loanConflict scope pc s i (ChildLoans.conflicts i bounds))
  let need := requireExclusive scope pc held s
  let openValue := fun i => do readOpening d s i; available i
  let word := readWord d slot s
  let fresh := requireFresh scope pc held s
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
  | .object (.reborrow dst src)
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
      for i in ValueInputs.cleanup d do
        available i
        cleared := mark cleared i false
      pure cleared
  | .protocol (.sendWord _ i) => unchanged do expectTy (slot i) .word; word (.reg i); pure s
  | .protocol (.recvWord _ i) => unchanged do
    unless (slot i).ty == .word do throw "channel receive requires a word destination"
    fresh i; pure (mark s i true)
  | .protocol _ | .choice | .joinStart => pure (s, s)
  | .scalar dst op => unchanged do fresh dst; op.inputs.forM read; pure (mark s dst true)
  | .openScalar dst _ args => unchanged do fresh dst; (OpenArg.reads args).forM read; pure (mark s dst true)
  | .set dst n | .countZeros _ dst n | .alloc dst n | .init dst n | .sinit dst n
  | .destination (.prepare dst n) => unchanged do fresh dst; word n; pure (mark s dst true)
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
      let origins ← scope.names.resolve named
      match origins with
      | .product a b => ScopedRecords.checkPair s[src]! a b
      | _ => ScopedRecords.checkSource s[src]! origins.first
      return moved.set! dst (.loan origins)
    return mark moved dst true
  | .compactClose dst src | .object (.openPrefix dst src _) | .object (.closePrefix dst src _)
  | .destination (.finish dst src) | .cellNew dst src | .cellTake src dst | .cellStorage dst src _ =>
    unchanged do need src; fresh dst; pure (mark (mark s src false) dst true)
  | .compactOpen dst src start => unchanged do
    need src; fresh dst; word start; pure (mark (mark s src false) dst true)
  | .drop i | .releaseEmpty i => unchanged do need i; pure (mark s i false)
  | .inject dst _ fields => unchanged do
    fresh dst; fields.forM need
    let moved := moveFields s dst fields
    let target := slot dst
    let some root := target.exactRoot? | return mark moved dst true
    let parent ← scope.names.index root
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
        let parent ← scope.names.index root
        ScopedRecords.checkSource s[src]! parent
        if (f.ty.scopeRoot? p.records).isSome then
          unless f.exactRoot? == some root do throw "a stored position must retain its exact view"
        opened := opened.set! i (← borrowState scope s i parent)
      else opened := mark opened i true
    return opened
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
  | .object (.beginPrefix dst _) => unchanged do fresh dst; pure (mark s dst true)
  | .object (.write view idx src _) => unchanged do need view; word idx; read src; pure s
  | .object (.project dst src index pr) => unchanged do
    fresh dst; read src; word index
    let r := pr.range
    if (slot dst).ty.isExclusiveView then requireField scope pc held s src r
    pure (s.set! dst (← borrowState scope s dst src (some (.range r))))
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
    let inplace := partition slot dst fields
    if inplace then
      unless s[dst]! matches .partitioned .. do newValue d slot s dst
      fields.forM read
    else
      fresh dst; fields.forM need
    let moved := moveFields s dst fields
    if let some named := (slot dst).origins then
      let origins ← scope.names.resolve named
      let parent := origins.first
      let restored := inplace && (s[dst]! matches .partitioned ..)
      requireParent scope moved dst parent restored
      if let .product _ second := origins then
        requireState d moved second true
        for (member,root) in ← pairedMembers p d dst parent second fields scope.names do
          ScopedRecords.checkSource s[member]! root
        return moved.set! dst (.paired parent second)
      checkPayloads scope s parent fields "record"
      for (inner, child) in ← nestedPositions p d s dst parent fields scope.names do
        ScopedRecords.checkSource s[inner]! child
      pure (moved.set! dst (.borrowed parent))
    else pure (mark moved dst true)
  | .unpack src fields => unchanged do
    let inplace := partition slot src fields
    if inplace then
      readOpening d s src; fields.forM (newValue d slot s)
    else
      openValue src; fields.forM fresh
    let opened ← openPayload scope s src fields inplace
    openPositions scope s opened src fields
  | .fromWords dst values => unchanged do fresh dst; values.forM word; pure (mark s dst true)
  | .store dst a b | .byteStore dst a b _ | .swap dst a b | .extendWithin dst a b =>
    unchanged do need dst; word a; word b; pure s
  | .load dst src idx | .byteLoad dst src idx _ | .octetLoad dst src idx _
  | .object (.read dst src idx _) | .smask dst src idx =>
    unchanged do fresh dst; read src; word idx; pure (mark s dst true)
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
    fresh dst; read src; pure (s.set! dst (← borrowState scope s dst src path.loanField))
  | .compactLast dst src => unchanged do
    fresh dst; read src; pure (s.set! dst (← borrowState scope s dst src))
  | .borrowCell dst src idx => unchanged do
    fresh dst; read src; word idx; pure (s.set! dst (← borrowState scope s dst src))
  | .relateRefs _ dst a b | .equalViews dst a b | .octetFind dst a b _ => unchanged do
    fresh dst; read a; read b; pure (mark s dst true)
  | .reserve buf n | .shrinkTo buf n => unchanged do need buf; word n; pure s
  | .sfind dst buf start limit => unchanged do
    fresh dst; read buf; word start; word limit; pure (mark s dst true)
  | .len dst src | .capacity dst src | .slen dst src | .scap dst src | .hashRef dst src
  | .object (.fill dst src _) => unchanged do fresh dst; read src; pure (mark s dst true)
  | .object (.pushPrefix buf elem _) | .put buf elem | .compactKeep buf elem => unchanged do need buf; need elem; pure (mark s elem false)
  | .object (.popPrefix buf elem) | .take buf elem | .compactNext buf elem | .compactNextBack buf elem => unchanged do
    need buf; available elem; requireState d s elem false; pure (mark s elem true)
  | .exchange buf idx elem | .exchangeField buf idx _ elem => unchanged do need buf; word idx; need elem; pure s
  | .copyWithin buf a b c | .smoveWithin buf a b c | .srotate buf a b c =>
    unchanged do need buf; word a; word b; word c; pure s
  | .reverseRange buf start count => unchanged do
    read buf; availableIn buf ((ChildLoans.window? d buf start count).map List.singleton)
    word start; word count; pure s
  | .copyFromSlice buf first stop src => unchanged do
    need buf; word first; word stop; read src; pure s
  | .appendSlice buf src => unchanged do need buf; read src; pure s
  | .shas cells idx => unchanged do read cells; word idx; pure s
  | .sput cells idx elem => unchanged do need cells; word idx; need elem; pure (mark s elem false)
  | .stake cells idx elem => unchanged do
    need cells; word idx; available elem; requireState d s elem false; pure (mark s elem true)
  | .smove src fromIdx dst toIdx => unchanged do need src; word fromIdx; need dst; word toIdx; pure s
  | .hash dst key => unchanged do fresh dst; need key; pure (mark s dst true)
  | .equal a b => unchanged do need a; need b; pure s
  | .compareKeys dst a b => unchanged do fresh dst; need a; need b; pure (mark s dst true)
  | .call name _ args windows => do
    for w in windows do word w.start; word w.count
    let callee ← findProc p name
    let bindings := args.zip callee.args
    let roots : CallRoots callee args := {}
    callee.withExitMasks (2 * callee.args.length) fun success refusal => do
      let mut yes := s
      let mut no := s
      for (actual, formal) in bindings do
        requireState d s actual formal.live
        mutableLoans scope pc s bindings actual formal
        if let some named := formal.origins then
          let held ← callLoan scope s available callee args actual formal named roots
          yes := if success formal.name then yes.set! actual held else mark yes actual false
          no := if refusal formal.name then no.set! actual held else mark no actual false
        else if !formal.ty.isBorrowed then
          if callee.args.head?.any (·.name == formal.name) then
            availableIn actual (ChildLoans.callWindows? d callee args)
          else available actual
          yes := mark yes actual (success formal.name)
          no := mark no actual (refusal formal.name)
      return (yes, no)

def effect (p : Program) (d : Proc) (s : Live) (op : Op) :=
  transfer {program := p, decl := d, slot := slotAt d} 0 (SlotState.hasLoan s) s op

end Vive.Core.Check
