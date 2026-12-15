-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Foreign.Profile

/-! Check the C calling convention or open table member of a foreign declaration. -/
namespace Vive.Core.Foreign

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

/-- Length pointers and output cells each publish one staged result.
    An inout cell copies its seed before the call. -/
inductive CArgument (α β : Type) where
  | input (hint : CInput) (value : α)
  | length (base : String) (view : α) (result : β)
  | cell (ty : CType) (seed : Option α) (result : β) (member : Option String := none)

def CArgument.input? : CArgument α β → Option (CInput × α)
  | .input hint value => some (hint,value)
  | .length base view _ => some (.lenptr base,view)
  | .cell .. => none

structure CFrame (α β : Type) where
  result : Option β
  arguments : Array (CArgument α β)

/-- Bind the direct return first, then each pointer result in hint order.
    Trailing inputs without hints pass as ordinary values. -/
def CCall.frame [Inhabited β] (abi : CCall) (inputs : List α) (outputs : List β) : Result (CFrame α β) := do
  let pointer := fun hint : CInput => hint matches .lenptr _ | .cell .. | .outMember ..
  let count := abi.inputs.countP pointer
  let slots := outputs.toArray
  unless slots.size >= count do throw "missing C pointer result"
  let returns := slots.size - count
  let arityOK := match abi.result with
    | .void | .zero | .nonzero | .endAt _ => returns == 0
    | .nonnegative => returns <= 1
    | .value | .nonnull | .nullable | .threadLocal | .globalCell => returns == 1
  unless arityOK do throw s!"wrong number of outputs for C {abi.result.spelling}"
  let mut args := #[]
  let mut next := returns
  let mut remaining := inputs
  for hint in abi.inputs do
    match hint with
    | .outMember base field => args := args.push (.cell (.scalar base) none slots[next]! (some field))
    | .cell ty false => args := args.push (.cell ty none slots[next]!)
    | _ =>
      let x :: rest := remaining | throw "too many C argument hints"
      remaining := rest
      args := args.push (match hint with
        | .lenptr base => .length base x slots[next]!
        | .cell ty _ => .cell ty (some x) slots[next]!
        | _ => .input hint x)
    if pointer hint then next := next + 1
  for x in remaining do args := args.push (.input .arg x)
  return ⟨if returns == 1 then outputs.head? else none, args⟩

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
  let frame ← abi.frame inputs outputs
  for a in frame.arguments do
    if let some (hint,s) := a.input? then
      unless hint.accepts (if editsInput d s then methodParam (s.ty, .edit) else param s.ty s.live) do
        throw s!"'{s.name}': incompatible C pointer hint"
    if let .cell ty (some s) .. := a then
      if editsInput d s then throw "an inout cell copies a value input"
      ty.checkCell s
  for s in outputs do
    unless d.isFreshSuccessResult s do throw "a native C return requires a fresh success-only result"
  if let some s := frame.result then
    if abi.result == .value then
      if product s.ty then
        unless abi.function?.getD .native == .native do
          throw "a native C product result uses its declared C type"
      else scalarResult s
    else unless s.ty == .word do throw s!"C {abi.result.spelling} requires a word result"
  for a in frame.arguments do
    match a with
    | .input .. => pure ()
    | .length _ _ s => unless s.ty == .word do throw "a C length result requires a word"
    | .cell (.scalar base) _ s (some field) =>
      unless isCSymbol base && isCSymbol field && s.ty == .word do
        throw "a projected C output requires a named type, a member and a word result"
    | .cell ty _ s _ => ty.checkCell s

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

def checkDeclaration (d : Proc) (symbol : String) (records : List Record := [])
    (types : Check.SlotChecks records := {}) : Result Unit := do
  checkProfile d records types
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
    let find := types.record.val
    let some r := find n | throw s!"unknown interface receiver '{n}'"
    unless d.foreignMode.borrowsBytes && d.callback.isNone && self.live &&
        d.liveOnExit true self && d.liveOnExit false self &&
        d.firstOwnerEdit? == firstOwnerEdit? records (.indirect member) d.args &&
        r.vtable.lookup member == some (args.map fun s => (s.ty,s.methodMode)) do
      throw s!"provider does not match interface slot '{n}.{member}'"
    if args.any (fun s => (receiverHandle? find (s.ty,s.methodMode)).isSome ||
          givesOwner find (s.ty,s.methodMode)) && args.any (fun s => !s.live && d.liveOnExit false s) then
      throw "a method returning a handle must be able to refuse without publishing results"
    return
  checkTransfers d
  if let some (kind, name) := HeaderRead.parse? symbol then return ← kind.check name d
  unless d.cCall?.any (·.function?.isSome) || isCSymbol symbol do
    throw "foreign symbol must be an ASCII C identifier, not a C keyword"

end Vive.Core.Foreign
