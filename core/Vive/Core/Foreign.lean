import Vive.Core.IR.AmbientSignature
import Vive.Identifier
import Vive.Core.Foreign.Parameters
import Vive.Core.Foreign.SlotEffects
import Vive.Core.IR.ObjectQueries
import Vive.Core.IR.Program
import Vive.Core.StorageProvider
import Vive.Core.Requirements.Structural
import Vive.Core.Methods

namespace Vive.Core

namespace Foreign

private def nativeSliceElement (records : List Record) (elem : Ty) :=
  elem == .bytes || ObjectShape.plainElement records elem

/-- A foreign byte view borrows the caller's storage for the duration of the call. -/
def checkedParam (d : Proc) (s : Slot) (records : List Record := []) : Result Param := do
  if s.ty.isByteView then
    unless d.foreignMode.borrowsBytes do throw "foreign byte views require noescape"
    unless s.live && d.liveOnExit true s && d.liveOnExit false s do
      throw "foreign byte inputs must remain live on both exits"
  else if d.foreignMode.borrowsBytes && s.ty != .word && !assemblyView s.ty && (d.nativeLeaf matches some (.assembly _)) then
    throw "assembly leaves admit only words, byte views and read-only slices"
  let shape := param s (recordOutput? records d s)
  if shape matches .objectRef _ | .objectSlice _ then
    unless d.foreignMode.borrowsBytes do throw "foreign object loans require noescape"
    unless s.live && d.liveOnExit true s && d.liveOnExit false s do
      throw "foreign object loans must remain live on both exits"
    if let .objectSlice elem := shape then
      if d.nativeLeaf matches some (.assembly _) then
        unless nativeSliceElement records elem do
          throw "assembly slices require plain C objects or byte views"
        return shape
    if sharedInterface records s.ty then return shape
    if (d.nativeLeaf matches some (.indirect _)) && (readerInput? records (s.ty,s.methodMode)).isSome then
      return shape
  if editsInput d s then
    unless d.foreignMode.borrowsBytes do throw "foreign edit inputs require noescape"
    unless d.liveOnExit true s && d.liveOnExit false s do
      throw "foreign edit inputs must remain live on both exits"
    let edit := methodParam (s.ty, .edit)
    if d.nativeLeaf matches some (.indirect _) then return edit
    if let .objectView elem := edit then
      unless ← ObjectShape.allBitsValid records elem do
        throw "foreign mutable views require unrestricted elements"
    else ObjectShape.validate records s.ty
    return edit
  if s.ty.byteCarrier matches .view true _ then throw "a foreign mutable view requires a live edit input"
  if let some ty := shape.objectType? then ObjectShape.validate records ty
  return shape

theorem writable_view_admission (d : Proc) (s : Slot) (ty : s.ty.byteCarrier = .mutbytes) :
    checkedParam d s = .ok .writeBytes ↔
      d.foreignMode.borrowsBytes = true ∧ s.live = true ∧
      d.liveOnExit true s = true ∧ d.liveOnExit false s = true := by
  have byte : s.ty.isByteView := by
    cases h : s.ty <;> simp [h,Ty.byteCarrier] at ty <;> rfl
  cases m : d.foreignMode <;> cases l : s.live <;> cases y : d.liveOnExit true s <;>
    cases n : d.liveOnExit false s <;>
    simp [checkedParam, editsInput, ForeignMode.borrowsBytes, param, Param.objectType?, byte, ty, m, l, y, n] <;>
    first | rfl | exact fun impossible => nomatch impossible

/-- A whole-buffer transfer changes custody on success. Ordinary refusal
preserves its entry occupancy and a retained input keeps its original descriptor. -/
def transfersOnSuccess (d : Proc) (s : Slot) : Bool :=
  match s.ty with
  | .buf _ => d.liveOnExit true s == !s.live && d.liveOnExit false s == s.live
  | _ => true

/-- All buffer slots of a parametric provider carry the same element type. At specialization
    the single variable becomes the concrete element; ordinary word-buffer providers keep their ABI. -/
private def transportShape (d : Proc) : Bool := Id.run do
  let elements := d.args.filterMap fun s => match s.ty with | .buf t => some t | _ => none
  let first :: rest := elements | return false
  unless rest.all (· == first) && d.args.all (fun s => s.ty == .word || (s.ty matches .buf _)) do return false
  match d.params with
  | [] => return true
  | [name] => return first == .var name
  | _ => return false

/-- A host that takes storage assumes custody independently of its result. -/
def consumed (d : Proc) (s : Slot) :=
  s.live && !d.liveOnExit true s && !d.liveOnExit false s

def checkScopedParam (d : Proc) (records : List Record) (s : Slot) : Result Unit := do
  if (d.nativeLeaf matches some (.indirect _)) && takesOwner records (s.ty,s.methodMode) then
    unless consumed d s do
      throw s!"'{s.name}': use take to transfer storage on both exits or edit to lend it"
  else if (d.nativeLeaf matches some (.indirect _)) && givesOwner records (s.ty,s.methodMode) then
    unless d.isFreshSuccessResult s do
      throw s!"'{s.name}': an open owner result must be fresh on success only"
  else if (d.nativeLeaf matches some (.indirect _)) && (receiverLoan? (s.ty,s.methodMode)).isSome then
    unless d.isFreshSuccessResult s && s.exactRoot? == d.args.head?.map (·.name) do
      throw s!"'{s.name}': an open loan result must borrow the receiver on success only"
  else
    let shape ← checkedParam d s records
    if shape matches .bufferIn | .bufferOut then throw "noescape leaves cannot transfer owned buffers"

/-- Admit the declaration and its scoped arguments, including borrowed stores. -/
def checkProfile (d : Proc) (records : List Record) : Result Unit := do
  let declaration := d.keyParams.isEmpty && d.orderParams.isEmpty &&
    d.locals.isEmpty && d.labels.isEmpty && d.body.isEmpty && d.tabulate.isNone && d.byteMap.isNone
  if d.callback.isSome && !d.foreignMode.borrowsBytes then
    throw "a scoped callback requires a noescape provider"
  if d.foreignMode == .transport then
    unless declaration && !d.floatFamily && transportShape d do
      throw "descriptor transfer requires words and whole buffers with one common element type"
  else if d.foreignMode.borrowsBytes then
    unless declaration && (d.params.isEmpty || d.callback.isSome) do
      throw "noescape leaves must be non-generic declarations without a body"
    -- Assembly passes every formal as an operand. A C driver can
    -- reserve a leading receiver or capture prefix for its opaque context.
    let args := match d.nativeLeaf with
      | some (.assembly _) => d.args
      | some (.indirect _) => d.args.drop 1
      | _ => if d.callback.isSome then d.args.drop d.callbackWidth else d.args
    args.forM (checkScopedParam d records)
  else unless declaration && d.params.isEmpty && d.args.all (fun s =>
      s.ty.isScalar || s.ty == .buf .word || (recordOutput? records d s).isSome ||
      (ObjectShape.validate records s.ty).isOk) do
    if d.args.any (fun s => s.ty matches .ref _ | .slice _ | .view true _) then throw "foreign object loans require noescape"
    if d.args.any (fun s => s.ty matches .named ..) then
      throw "foreign record outputs must be fresh, success-only records of words constructible in the declaring module"
    if d.args.any (·.ty.isByteView) then throw "foreign byte views require noescape"
    throw "foreign leaves must be non-generic declarations of words or owned word buffers without a body"

/-- A direct provider transfers a whole descriptor only on success. -/
def checkTransfers (d : Proc) : Result Unit := do
  unless d.args.all (transfersOnSuccess d) do
    let kind := if d.foreignMode == .transport then "transported buffer" else "foreign word buffer"
    throw s!"a {kind} must transfer on success and keep its entry occupancy on refusal"

def checkShape (d : Proc) (records : List Record := []) : Result Unit := do
  checkProfile d records
  checkTransfers d

def assemblyNames (args : List Slot) :=
  args.flatMap fun s => if assemblyView s.ty then [s.name, s.name ++ "_len"] else [s.name]

def checkOperands (args : List Slot) (names : List String) (v : Assembly.Variant) : Result Unit := do
  let some refs := v.references? | throw "unterminated named assembly operand"
  if let some unknown := refs.find? (!names.contains ·) then throw s!"unknown assembly operand '{unknown}'"
  if let some missing := args.find? (fun s => !s.live && !refs.contains s.name) then
    throw s!"assembly output '{missing.name}' needs an operand"

/-- A scratch register starts with one live scalar from the declared operands. -/
def assemblyInput (s : Slot) (name : String) (mode : Assembly.InputMode) : Bool :=
  s.live && ((s.ty == .word && name == s.name) ||
    (mode == .scratch && assemblyView s.ty && (name == s.name || name == s.name ++ "_len")))

def checkInputModes (args : List Slot) (v : Assembly.Variant) : Result Unit := do
  v.inputModes.forM fun (name,mode) => do
    unless v.inputMode? name == some mode do throw s!"conflicting operand modes for '{name}'"
    unless args.any (assemblyInput · name mode) do
      throw (match mode with
        | .rm => s!"operand rm '{name}' requires a live word input"
        | .scratch => s!"operand scratch '{name}' requires a live word, address or length")

/-- Plain objects admit either loan. Byte descriptors require a shared owner. -/
def regionLoan (records : List Record) (owner view : Slot) : Bool :=
  match owner.ty, owner.methodMode, view.ty with
  | .named .., .edit, .mutbytes => true
  | .named .., .edit, .view true elem => ObjectShape.plainElement records elem
  | .ref _, .input, .ref _ => true
  | .ref _, .input, .slice elem => nativeSliceElement records elem
  | _, _, _ => false

def oneObject (ty : Ty) := ty matches .ref _

/-- The caller retains the owner. Only the successful exit lends its storage. -/
def checkRegion (d : Proc) (records : List Record) (address extent : String) : Result Unit := do
  let [owner,view] := d.args | throw "a region takes one owner and lends one range"
  unless oneObject view.ty == (extent == "1") do
    throw "a single object needs just its address field, a range needs an extent field"
  unless d.callback.isNone && d.cCall?.isNone && d.foreignMode == .noescape &&
      regionLoan records owner view && d.liveOnExit true owner && d.liveOnExit false owner &&
      d.isFreshSuccessResult view && view.exactRoot? == some owner.name do
    throw "a region must lend mutbytes or a mutable view of plain C objects from its edited owner, or a reference or a slice of bytes or plain C objects from its shared owner on success only"
  discard <| regionFields d records address extent

def checkResidentType (ty : Ty) (records : List Record) : Result Unit := do
  unless (ty.collectParams (ThreadAccess.transfer.step records)).isSome && (ty.dropParams records).isSome do
    throw "initialize requires a mobile value with a disposer"

/-- The grant supplies vacant storage. Only success transfers the value and publishes its disposer. -/
def checkInitialize (d : Proc) (records : List Record) : Result Unit := do
  let [addr,item,dispose] := d.args | throw "initialize expects an address, a value and its disposer"
  unless d.callback.isNone && d.cCall?.isNone && d.foreignMode == .noescape &&
      addr.ty == .word && decide (addr.methodMode = .input) && d.liveOnExit true addr && d.liveOnExit false addr &&
      item.live && !d.liveOnExit true item && d.liveOnExit false item &&
      dispose.ty == .word && d.isFreshSuccessResult dispose do
    throw "initialize must retain the address and transfer the value for a disposer on success only"
  checkResidentType item.ty records

/-- Both location forms preserve each input on both exits. -/
def locationInput (d : Proc) (s : Slot) :=
  decide (s.methodMode = .input) && d.liveOnExit true s && d.liveOnExit false s

def checkLocation (d : Proc) : Result Unit := do
  unless d.callback.isNone && d.cCall?.isNone && d.foreignMode == .noescape do
    throw "location requires a direct region declaration"
  match d.args with
  | [item,addr] =>
    unless (oneObject item.ty || item.ty.byteCarrier == .bytes) && locationInput d item &&
        addr.ty == .word && d.isFreshSuccessResult addr do
      throw "location must retain a shared reference or byte view and publish a word on success only"
  | [owner,addr,item] =>
    unless oneObject owner.ty && locationInput d owner && addr.ty == .word && locationInput d addr &&
        oneObject item.ty && d.isFreshSuccessResult item && item.exactRoot? == some owner.name do
      throw "a location loan needs a shared anchor, an address and a fresh reference rooted at the anchor"
  | _ => throw "expected a shared operand and an address, or an anchor, address and reference"

/-- The buffer may be empty. Its element fixes the native layout after specialization. -/
def checkLayout (d : Proc) : Result Unit := do
  let [witness,size,alignment] := d.args | throw "layout expects a buffer, size and alignment"
  let .ref (.buf _) := witness.ty | throw "layout needs a shared buffer of the measured type"
  unless d.callback.isNone && d.cCall?.isNone && d.foreignMode == .noescape && locationInput d witness &&
      size.ty == .word && d.isFreshSuccessResult size &&
      alignment.ty == .word && d.isFreshSuccessResult alignment do
    throw "layout needs fresh size and alignment words"

/-- A direct region adapter calls exactly one checked worker. -/
def checkRegionWorker (d : Proc) (op : String) : Result Unit := do
  unless d.callback.isSome && !d.callbackLoans && d.cCall?.isNone && d.foreignMode == .noescape do
    throw s!"region {op} requires a direct scoped worker"

def checkReadOnly (arg : Option Slot) : Result Unit := do
  if let some s := arg then
    if s.ty.byteCarrier == .mutbytes then throw s!"mutable assembly input '{s.name}' requires edit"

/-- Native instructions have no C symbol. Their operands and both
    exit shapes still form an interface with the calling procedure. -/
def checkInstruction (d : Proc) (records : List Record) : Result Unit := do
  if let some (.assembly variants) := d.nativeLeaf then
    unless d.isPrivate && d.foreignMode == .noescape do throw "assembly requires a private leaf with call-scoped operands"
    checkShape d records
    let args := d.args.toArray
    d.requiredReadOnly.forM fun i => checkReadOnly args[i]?
    if variants.any (·.instructions.isEmpty) then
      unless d.args.isEmpty && variants.all (fun v => v.instructions.isEmpty && v.clobbers.isEmpty) do
        throw "empty assembly implementation"
    unless d.args.all (fun s => d.liveOnExit false s == s.live && (s.live || d.liveOnExit true s)) do
      throw "assembly refusal must preserve inputs and success must publish each fresh word"
    let names := assemblyNames d.args
    unless names.all (fun n => Vive.Identifier.valid n) && Vive.allDistinct names do
      throw "assembly operand names must be distinct register identifiers"
    variants.forM (checkOperands d.args names)
    variants.forM (checkInputModes d.args)
  else if let some (.ambient op) := d.nativeLeaf then
    let slots := d.args.map fun s => (s.ty, s.live, d.liveOnExit true s, d.liveOnExit false s)
    let outputs := (← op.outputs).map fun ty => (ty,false,true,false)
    unless slots == ((← op.inputs).map fun t => (t,true,true,true)) ++ outputs do
      throw "invalid ambient floating instruction signature"
  else if let some (.region address extent) := d.nativeLeaf then
    if address == "initialize" && extent == "-" then checkInitialize d records
    else if address == "construct" && extent == "-" then checkRegionWorker d address
    else if address == "location" && extent == "-" then checkLocation d
    else if address == "layout" && extent == "-" then checkLayout d
    else if address == "edit" && extent == "-" then checkRegionWorker d address
    else checkRegion d records address extent
  else throw "expected a native instruction"

def checkCallbackArity (target : Proc) (types : List Ty) : Result Unit := do
  unless target.params.length == types.length do
    throw s!"callback '{target.name}' expects {target.params.length} type arguments"

/-- Compare names through their formal positions, including both exit masks,
    brands and normalized loan origins. Only an address may change type. -/
def editPair (source target : Methods.Formal) (readOnly workerReadOnly : Bool) : Bool :=
  if source.ty == target.ty then
    decide (source = target) && (!readOnly || workerReadOnly)
  else
    source.ty == .word && !target.ty.isScalar && !workerReadOnly &&
      source.entry && source.yes && source.no && decide (source = {target with ty := .word})

def checkEditWorker (d target : Proc) (types : List Ty) : Result Unit := do
  let left := Methods.formals d []
  let right := Methods.formals target (target.params.zip types)
  let pairs := left.zip right
  unless !d.capabilities.used && !target.capabilities.used && left.length == right.length &&
      pairs.any (fun (a,b) => a.ty != b.ty) do
    throw "region edit must replace at least one address in a matching worker frame"
  let inputs := Std.HashSet.ofList d.requiredReadOnly
  let kept := Std.HashSet.ofList target.requiredReadOnly
  pairs.zipIdx.forM fun ((a,b),i) => do
    unless editPair a b (inputs.contains i) (kept.contains i) do
      throw s!"region edit argument {i+1} must match the worker or address an edit retained on both exits"

/-- The producer borrows its seed and fills one vacant place on success. -/
def checkProducer (d target : Proc) (types : List Ty) (records : List Record) : Result Unit := do
  let [addr,seed,dispose] := d.args | throw "initialize via expects an address, a shared seed and a disposer result"
  let [arg,item] := target.args | throw "initialize via expects a producer taking a shared seed and returning one value"
  let bind := target.params.zip types
  unless !d.capabilities.used && !target.capabilities.used &&
      addr.ty == .word && locationInput d addr &&
      oneObject seed.ty && locationInput d seed &&
      arg.ty.subst bind == seed.ty && locationInput target arg &&
      dispose.ty == .word && d.isFreshSuccessResult dispose && target.isFreshSuccessResult item do
    throw "initialize via must retain the seed and publish the producer's disposer on success"
  checkResidentType (item.ty.subst bind) records

private def retainedLoans (p : Proc) : Slot → Bool :=
  let yes := Std.HashSet.ofList p.yes
  let no := Std.HashSet.ofList p.no
  fun s => s.live && yes.contains s.name && no.contains s.name

/-- C receives the capture prefix as one opaque context. Each synchronous
    invocation retains those inputs on both ordinary exits. Remaining
    arguments must have the regular scoped C ABI. -/
def checkCallback (d target : Proc) (types : List Ty) (records : List Record) : Result Unit := do
  checkCallbackArity target types
  if target.capabilities.used then throw "a C callback cannot receive protocol grants"
  let some context := d.args.head? | throw "missing callback context"
  let bind := target.params.zip types
  let receiver :: args := target.args.map (fun s => {s with ty := s.ty.subst bind}) |
    throw "missing callback receiver"
  unless context.ty == receiver.ty && d.acceptsReceiver context.ty do
    throw "the callback receiver must match the driver's context"
  let retained := fun (p : Proc) (s : Slot) =>
    s.live && p.liveOnExit true s && p.liveOnExit false s
  unless retained d context && retained target receiver do
    throw "a scoped callback must retain its context on both exits"
  if d.requiredReadOnly.contains 0 && !target.requiredReadOnly.contains 0 && !(context.ty matches .ref _) then
    throw "the callback requires an edit context"
  if d.callbackLoans then
    let loans := d.callbackWidth - 1
    unless d.callbackPrefix <= d.args.length && loans <= args.length do throw "missing callback loan"
    let supplied := retainedLoans d
    let kept := retainedLoans target
    let readOnly := Std.HashSet.ofList d.requiredReadOnly
    let required := Std.HashSet.ofList target.requiredReadOnly
    for ((source,formal),i) in (((d.args.drop 1).take loans).zip args).zipIdx 1 do
      if readOnly.contains i && !required.contains i then
        throw s!"callback loan {formal.name} requires edit access"
      unless source.ty.isLoanDescriptor && source.ty == formal.ty && supplied source && kept formal do
        throw s!"callback loan {formal.name} must match and retain {source.name} on both exits"
  let receiverFrame := {target with foreignMode := d.foreignMode}
  for s in args.drop (d.callbackWidth - 1) do
    if s.ty matches .buf _ then throw "a scoped callback cannot transfer owned buffers"
    if s.methodMode == .edit then
      unless retained target s do throw "callback edits must remain live on both exits"
      let elem := match s.ty with | .view true t => t | t => t
      ObjectShape.validate records elem
    else
      discard <| checkedParam receiverFrame s records

/-- The existing native signature describes the stateless callback rather
    than the provider. Ordinary C calls named callback keep their meaning. -/
def callbackBase? (d : Proc) : Option String := do
  guard (d.foreignSymbol == some "callback" && d.callback.isSome)
  let abi ← d.cCall?
  guard (abi.result == .void)
  let [.ptr base false] := abi.inputs | none
  return base

/-- A static entry has no driver frame. Its caller supplies the sole word
    argument when the pointer is invoked, possibly after the getter returns. -/
def checkDriverCallback (d target : Proc) (types : List Ty) (records : List Record) : Result Unit := do
  checkCallbackArity target types
  if let some (.region "construct" "-") := d.nativeLeaf then return ← checkProducer d target types records
  if d.isRegion then return ← checkEditWorker d target types
  if (callbackBase? d).isNone then
    return ← checkCallback d target types records
  let [ptr] := target.args | throw "a C callback pointer worker takes one word"
  unless ptr.ty == .word && ptr.live && target.liveOnExit true ptr && target.liveOnExit false ptr &&
      !editsInput target ptr && !target.capabilities.used && types.isEmpty do
    throw "a C callback pointer worker needs a retained word and no captures or outputs"

private def CInput.accepts (hint : CInput) (param : Param) : Bool :=
  match hint with
  | .arg => true
  | .address _ => param == .wordIn
  | .fnptr name => isCSymbol name && param == .wordIn
  | .cell .. | .outMember .. => false
  | .lenptr base => isCBase base && (param matches .readBytes | .writeBytes)
  | .ptr base ro | .data base ro =>
    if param matches .readBytes | .writeBytes then
      ["char", "void", "uint8_t"].contains base && (ro || param == .writeBytes)
    else
      (hint matches .ptr ..) && isCBase base && match param with
        | .wordIn | .objectEdit _ => true
        | .objectRef _ => ro
        | _ => false

/-- Pair the written hints with live arguments. A fresh result pointer
    occupies a position of its own. Omitted trailing hints pass values. -/
inductive CArgument (α : Type) where
  | input (hint : CInput) (value : α)
  | cell (ty : CType) (initial : Option α) (member : Option String := none)

def CCall.arguments? (abi : CCall) (inputs : List α) : Option (Array (CArgument α)) := do
  let mut args := #[]
  let mut remaining := inputs
  for hint in abi.inputs do
    match hint with
    | .outMember base field => args := args.push (.cell (.scalar base) none (some field))
    | .cell ty false => args := args.push (.cell ty none)
    | _ =>
      let x :: rest := remaining | none
      remaining := rest
      args := args.push (match hint with
        | .cell ty _ => .cell ty (some x)
        | _ => .input hint x)
  for x in remaining do args := args.push (.input .arg x)
  return args

private def scalarResult (s : Slot) : Result Unit := do
  unless s.ty == .boolean || (ObjectShape.scalar s.ty).bytePlain do
    throw "a native C value requires an unrestricted scalar"

private def CType.checkCell (ty : CType) (s : Slot) : Result Unit := do
  match ty with
  | .pointer base _ =>
    unless isCBase base && s.ty == .word do throw "a native C pointer requires a word"
  | .scalar base =>
    unless isCBase base && base != "void" do throw "expected a C scalar output type"
    scalarResult s
  | .native => throw "a native output pointer needs an explicit C type"

private def CCall.check (abi : CCall) (d : Proc) (records : List Record) : Result Unit := do
  -- The declaration profile has already checked the fields and representation.
  let product : Ty → Bool
    | .named name _ => (records.find? (·.name == name)).any Record.isCProduct
    | _ => false
  unless (d.nativeLeaf matches some (.external _)) && d.callback.isNone && d.foreignMode != .transport do
    throw "a native return convention requires a direct C provider"
  let (inputs, outputs) := d.args.partition (·.live)
  if abi.result.isCell then
    unless abi.inputs.isEmpty && inputs.length <= 1 && inputs.all (fun s => s.ty == .word && !editsInput d s) do
      throw s!"{abi.result.spelling} expects no input or one word by value to replace the cell"
  for s in inputs do
    unless s.ty.isScalar || s.ty.isByteView || (s.ty matches .ref _) || editsInput d s || product s.ty do
      throw s!"'{s.name}': expected a scalar, a byte view, a C product or a borrowed C object"
  if let some fn := abi.function? then
    unless d.args.head?.any (fun s => s.live && s.ty == .word && d.foreignSymbol == some s.name) do
      throw "a C function address must name the first live word input"
    let returnsPointer := abi.result == .nonnull || abi.result == .nullable
    match fn with
    | .pointer base _ =>
      unless returnsPointer && isCBase base do throw "unexpected C function return pointer"
    | .scalar name =>
      unless abi.result == .value && isCBase name && name != "void" do
        throw "a named C scalar result requires value mode and a C type"
    | .native =>
      if returnsPointer then throw "a C function returning an address requires its pointer type"
  if abi.inputs.tail.any (· matches .address _) then throw "a C function address must be first"
  if let .endAt view := abi.result then
    unless inputs.any (fun s => s.name == view && s.ty.isByteView) do
      throw "a C end pointer requires a named byte view input"
  let some args := abi.arguments? inputs | throw "too many C argument hints"
  for a in args do
    match a with
    | .input hint s =>
      unless hint.accepts (if editsInput d s then methodParam (s.ty, .edit) else param s) do
        throw s!"'{s.name}': incompatible C pointer hint"
    | .cell ty seed _ =>
      if let some s := seed then
        if editsInput d s then throw "an inout cell copies a value input"
        ty.checkCell s
  let pointers := abi.inputs.filter (· matches .lenptr _ | .cell .. | .outMember ..)
  unless outputs.length >= pointers.length do throw "missing C pointer result"
  let returns := outputs.length - pointers.length
  let arityOK := match abi.result with
    | .void | .zero | .nonzero | .endAt _ => returns == 0
    | .nonnegative => returns <= 1
    | .value | .nonnull | .nullable | .threadLocal | .globalCell => returns == 1
  unless arityOK do throw s!"wrong number of outputs for C {abi.result.spelling}"
  for s in outputs do
    unless d.isFreshSuccessResult s do throw "a native C return requires a fresh success-only result"
  let (direct, indirect) := outputs.splitAt returns
  for s in direct do
    if abi.result == .value then
      if product s.ty then
        unless abi.function?.getD .native == .native do
          throw "a native C product result uses its declared C type"
      else scalarResult s
    else unless s.ty == .word do throw s!"C {abi.result.spelling} requires a word result"
  for (s,hint) in indirect.zip pointers do
    match hint with
    | .cell ty _ => ty.checkCell s
    | .outMember base field =>
      unless isCSymbol base && isCSymbol field && s.ty == .word do
        throw "a projected C output requires a named type, a member and a word result"
    | _ => unless s.ty == .word do throw "a C length result requires a word"

/-- The ordinary ABI check already requires a fresh success-only result.
    Header reads have no implicit arguments, edited operands or output cells. -/
private def HeaderRead.check (kind : HeaderRead) (name : String) (d : Proc) : Result Unit := do
  unless isCSymbol name do throw "expected a single C identifier in a header read"
  let some abi := d.cCall? | throw "a C header read requires a return convention"
  let (inputs, outputs) := d.args.partition (·.live)
  let [result] := outputs | throw "a C header read requires one fresh result"
  if kind = .member then
    let [s] := inputs | throw "a C member read requires one word address"
    unless d.foreignMode.borrowsBytes && s.ty == .word && !editsInput d s &&
        d.liveOnExit true s && d.liveOnExit false s do
      throw "a C member read requires a retained noescape word input"
    let [.ptr base _] := abi.inputs | throw "a C member read requires one typed pointer"
    unless isCSymbol base do throw "a C member read needs the name of a record type"
  else unless inputs.isEmpty && abi.inputs.isEmpty do
    throw "a C header query takes no inputs"
  match kind, abi.result with
  | .member, .value | .constant, .value => scalarResult result
  | .defined, .value =>
    unless result.ty == .word || result.ty == .boolean do throw "defined requires a word or bool result"
  | .size, .value =>
    unless result.ty == .word do throw "sizeof requires a word result"
  | .alignment, .value =>
    unless result.ty == .word do throw "alignof requires a word result"
  | .member, .nullable | .member, .nonnull | .constant, .nullable | .constant, .nonnull
  | .address, .nullable | .address, .nonnull => pure ()
  | _, _ => throw "incompatible C header read and return convention"

def checkDeclaration (d : Proc) (symbol : String) (records : List Record := []) : Result Unit := do
  checkProfile d records
  if let some base := callbackBase? d then
    let [slot] := d.args | throw "a C callback pointer requires one fresh word result"
    unless isCBase base && d.isFreshSuccessResult slot && slot.ty == .word &&
        d.foreignMode == .noescape false false && d.callback.isSome &&
        !d.callbackLoans && d.params.isEmpty do
      throw "a C callback pointer requires a typed argument, a worker and one fresh word result"
    return
  if let some abi := d.cCall? then abi.check d records
  if !d.foreignMode.borrowsBytes && d.args.any (editsInput d) then
    throw "foreign edit inputs require noescape"
  if let some (.indirect member) := d.nativeLeaf then
    let self :: args := d.args | throw "missing interface receiver"
    let .ref (.named n []) := self.ty | throw "an open interface needs a borrowed receiver"
    let some r := records.find? (·.name == n) | throw s!"unknown interface receiver '{n}'"
    unless d.foreignMode.borrowsBytes && d.callback.isNone && self.live &&
        d.liveOnExit true self && d.liveOnExit false self &&
        d.firstOwnerEdit? == firstOwnerEdit? records (.indirect member) d.args &&
        r.vtable.lookup member == some (args.map fun s => (s.ty,s.methodMode)) do
      throw s!"provider does not match interface slot '{n}.{member}'"
    if args.any (fun s => (receiverHandle? records (s.ty,s.methodMode)).isSome ||
          givesOwner records (s.ty,s.methodMode)) && args.any (fun s => !s.live && d.liveOnExit false s) then
      throw "a method returning a handle must be able to refuse without publishing results"
    return
  checkTransfers d
  if let some (kind, name) := HeaderRead.parse? symbol then return ← kind.check name d
  unless d.cCall?.any (·.function?.isSome) || isCSymbol symbol do
    throw "foreign symbol must be an ASCII C identifier, not a C keyword"

theorem descriptor_exits (d : Proc) (s : Slot) (h : s.ty = .buf elem) :
    transfersOnSuccess d s = true ↔
    d.liveOnExit true s = !s.live ∧ d.liveOnExit false s = s.live := by
  simp [transfersOnSuccess, h]

theorem word_buffer_exits (d : Proc) (s : Slot) (h : s.ty = .buf .word) :
    transfersOnSuccess d s = true ↔
    d.liveOnExit true s = !s.live ∧ d.liveOnExit false s = s.live := by
  exact descriptor_exits d s h

/-- A vacant buffer output is copied from staging exactly on the successful
foreign exit. A refusing provider cannot publish its staged descriptor. -/
theorem descriptor_output_publication {d : Proc} {s : Slot} {i : Nat}
    (atArg : d.args[i]? = some s) (buffer : s.ty = .buf elem) (vacant : s.live = false)
    (admitted : transfersOnSuccess d s = true) (ok : Bool) :
    (s,i) ∈ exitWrites d (vacantParams d.args.zipIdx) ok ↔ ok = true := by
  obtain ⟨yes,no⟩ := (descriptor_exits d s buffer).mp admitted
  rw [mem_exitWrites]
  cases ok <;> simp_all [Proc.liveOnExit]

theorem buffer_output_publication {d : Proc} {s : Slot} {i : Nat}
    (atArg : d.args[i]? = some s) (buffer : s.ty = .buf .word) (vacant : s.live = false)
    (admitted : transfersOnSuccess d s = true) (ok : Bool) :
    (s,i) ∈ exitWrites d (vacantParams d.args.zipIdx) ok ↔ ok = true := by
  exact descriptor_output_publication atArg buffer vacant admitted ok

/-- The emitter publishes a fresh staged value exactly on success. On refusal
    the provider may have written none, some, or all of its fields. -/
theorem record_output_publication {d : Proc} {s : Slot} {i : Nat}
    (atArg : d.args[i]? = some s) (admitted : recordOutput? records d s = some fields) (ok : Bool) :
    (s,i) ∈ exitWrites d (vacantParams d.args.zipIdx) ok ↔ ok = true := by
  have fresh : d.isFreshSuccessResult s = true := by
    cases entry : d.isFreshSuccessResult s with
    | true => rfl
    | false =>
      unfold recordOutput? at admitted
      split at admitted <;> simp_all [guard] <;> cases admitted
  rw [mem_exitWrites]
  cases ok <;> simp_all [Proc.isFreshSuccessResult, Proc.liveOnExit]

/-- Writes form a subsequence of the declaration order, so each formal index
    occurs at most once, even when an unchecked exit repeats a name. -/
theorem writeIndices_sublist (d : Proc) (ok : Bool) :
    ((exitWrites d (vacantParams d.args.zipIdx) ok).map Prod.snd).Sublist (List.range d.args.length) := by
  have sub : (exitWrites d (vacantParams d.args.zipIdx) ok).Sublist d.args.zipIdx :=
    List.filter_sublist.trans List.filter_sublist
  simpa [List.range_eq_range'] using sub.map Prod.snd

theorem writeIndices_nodup (d : Proc) (ok : Bool) :
    ((exitWrites d (vacantParams d.args.zipIdx) ok).map Prod.snd).Nodup :=
  (writeIndices_sublist d ok).nodup List.nodup_range

end Foreign

def checkNativeOrigins (p : Checked) (trusted : List String) : Result Unit := do
  if let some selected := StorageProvider.required? p.records then
    let roots := p.procs.flatMap fun q => q.decl.slots.map (·.ty)
    for (r, a) in ← selected roots do
      unless a.callee?.isSome || trusted.contains r.origin do
        throw s!"{a.description} for '{r.name}' requires --trust-foreign-module for '{r.origin}'"
  for leaf in p.procs do
    if let some (.linked w) := leaf.decl.nativeLeaf then
      if let some missing := w.grants.find? (!trusted.contains ·) then
        throw s!"linked procedure '{leaf.decl.name}' requires host grant '{missing}'"
    if leaf.decl.nativeLeaf matches some (.assembly _) then
      unless trusted.contains ("asm:" ++ leaf.decl.origin) do
        throw s!"assembly leaf '{leaf.decl.name}' requires --trust-asm-module for '{leaf.decl.origin}'"
    if leaf.decl.isRegion then
      unless trusted.contains ("region:" ++ leaf.decl.origin) do
        throw s!"native region '{leaf.decl.sourceName}' requires --trust-region-module for '{leaf.decl.origin}'"
    if leaf.decl.nativeLeaf matches some (.ambient _) then
      unless trusted.contains leaf.decl.origin do
        throw s!"ambient floating instruction '{leaf.decl.name}' requires --trust-foreign-module for '{leaf.decl.origin}'"

private def untrustedBinding (trusted : List String) (leaf : CheckedProc) : Option (String × String) :=
  leaf.decl.foreignSymbol.bind fun symbol =>
    if trusted.contains leaf.decl.origin then none else some (leaf.decl.origin, symbol)

/-- Only the host can grant native authority to a declaring module. Source
    imports and calls do not grant that authority to their dependencies. -/
def checkForeignOrigins (p : Checked) (trusted : List String) : Result Unit :=
  match p.procs.findSome? (untrustedBinding trusted) with
  | none => .ok ()
  | some (origin, symbol) => .error s!"foreign symbol '{symbol}' requires host trust for declaring module '{origin}'"

private theorem untrustedBinding_none (trusted : List String) (leaf : CheckedProc) :
    untrustedBinding trusted leaf = none ↔
    ∀ symbol, leaf.decl.foreignSymbol = some symbol → leaf.decl.origin ∈ trusted := by
  cases binding : leaf.decl.foreignSymbol <;> by_cases granted : leaf.decl.origin ∈ trusted <;>
    simp [untrustedBinding, binding, granted]

theorem checkForeignOrigins_iff (p : Checked) (trusted : List String) :
    checkForeignOrigins p trusted = .ok () ↔
    ∀ leaf ∈ p.procs, ∀ symbol, leaf.decl.foreignSymbol = some symbol → leaf.decl.origin ∈ trusted := by
  have all : checkForeignOrigins p trusted = .ok () ↔
      p.procs.findSome? (untrustedBinding trusted) = none := by
    cases h : p.procs.findSome? (untrustedBinding trusted) with
    | none => simp [checkForeignOrigins, h]
    | some pair => cases pair; simp [checkForeignOrigins, h]
  rw [all, List.findSome?_eq_none_iff]
  simp only [untrustedBinding_none]

end Vive.Core
