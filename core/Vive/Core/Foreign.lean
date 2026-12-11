-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Foreign.Declaration
import Vive.Core.IR.AmbientSignature
import Vive.Core.Requirements.Structural
import Vive.Core.Methods.Frame

/-! Native instruction and callback admission. Ordinary providers use
    `Foreign.Declaration`. Both use the slot rules in `Foreign.Profile`.
    `Foreign.Publication` proves which staged outputs reach the caller. -/
namespace Vive.Core.Foreign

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

end Vive.Core.Foreign
