-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Foreign.Parameters
import Vive.Core.Foreign.SlotEffects
import Vive.Core.Check.SlotType

/-! Admission shared by foreign declarations and native instructions. -/
namespace Vive.Core.Foreign

/-- A shared native slice can also contain borrowed byte descriptors. -/
def nativeSliceElement (records : List Record) (elem : Ty) :=
  elem == .bytes || ObjectShape.plainElement records elem

/-- A foreign byte view borrows the caller's storage for the duration of the call. -/
def checkedParam (d : Proc) (s : Slot) (records : List Record := [])
    (types : Check.SlotChecks records := {}) : Result Param := do
  if s.ty.isByteView then
    unless d.foreignMode.borrowsBytes do throw "foreign byte views require noescape"
    unless s.live && d.liveOnExit true s && d.liveOnExit false s do
      throw "foreign byte inputs must remain live on both exits"
  else if (d.nativeLeaf matches some (.assembly _)) && !assemblyInteger s.ty && !assemblyView s.ty then
    throw "assembly leaves admit only unrestricted integers, byte views and read-only slices"
  let shape := param s.ty s.live (recordOutput? records d s)
  if shape matches .objectRef _ | .objectSlice _ then
    unless d.foreignMode.borrowsBytes do throw "foreign object loans require noescape"
    unless s.live && d.liveOnExit true s && d.liveOnExit false s do
      throw "foreign object loans must remain live on both exits"
    if let .objectSlice elem := shape then
      if d.nativeLeaf matches some (.assembly _) then
        unless nativeSliceElement records elem do
          throw "assembly slices require plain C objects or byte views"
        return shape
    let find := types.record.val
    if sharedInterface find s.ty then return shape
    if (d.nativeLeaf matches some (.indirect _)) && (readerInput? find (s.ty,s.methodMode)).isSome then
      return shape
  if editsInput d s then
    unless d.foreignMode.borrowsBytes do throw "foreign edit inputs require noescape"
    unless d.liveOnExit true s && d.liveOnExit false s do
      throw "foreign edit inputs must remain live on both exits"
    let edit := methodParam (s.ty, .edit)
    if d.nativeLeaf matches some (.indirect _) then return edit
    if let .objectView elem := edit then
      unless ← types.product.val elem do
        throw "foreign mutable views require unrestricted elements"
    else discard (types.product.val s.ty)
    return edit
  if s.ty.byteCarrier matches .view true _ then throw "a foreign mutable view requires a live edit input"
  if shape matches .objectSlice .bytes then return shape
  if let some ty := shape.objectType? then discard (types.product.val ty)
  return shape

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

def checkScopedParam (d : Proc) (types : Check.SlotChecks records) (s : Slot) : Result Unit := do
  let find := types.record.val
  if (d.nativeLeaf matches some (.indirect _)) && takesOwner find (s.ty,s.methodMode) then
    unless consumed d s do
      throw s!"'{s.name}': use take to transfer storage on both exits or edit to lend it"
  else if (d.nativeLeaf matches some (.indirect _)) && givesOwner find (s.ty,s.methodMode) then
    unless d.isFreshSuccessResult s do
      throw s!"'{s.name}': an open owner result must be fresh on success only"
  else if (d.nativeLeaf matches some (.indirect _)) && (receiverLoan? (s.ty,s.methodMode)).isSome then
    unless d.isFreshSuccessResult s && s.exactRoot? == d.args.head?.map (·.name) do
      throw s!"'{s.name}': an open loan result must borrow the receiver on success only"
  else
    let shape ← checkedParam d s records types
    if shape matches .bufferIn | .bufferOut then throw "noescape leaves cannot transfer owned buffers"

/-- Admit the declaration and its scoped arguments, including borrowed stores. -/
def checkProfile (d : Proc) (records : List Record) (types : Check.SlotChecks records := {}) : Result Unit := do
  let declaration := d.bounds.isEmpty &&
    d.locals.isEmpty && d.labels.isEmpty && d.body.isEmpty && d.tabulate.isNone && d.byteMap.isNone
  if d.callback.isSome && !d.foreignMode.borrowsBytes then
    throw "a scoped callback requires a noescape provider"
  if d.foreignMode == .transport then
    unless declaration && transportShape d do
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
    args.forM (checkScopedParam d types)
  else unless declaration && d.params.isEmpty && d.args.all (fun s =>
      s.ty.isScalar || s.ty == .buf .word || (recordOutput? records d s).isSome ||
      (types.product.val s.ty).isOk) do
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

/-- The existing native signature describes the stateless callback rather
    than the provider. Ordinary C calls named callback keep their meaning. -/
def callbackBase? (d : Proc) : Option String := do
  guard (d.foreignSymbol == some "callback" && d.callback.isSome)
  let abi ← d.cCall?
  guard (abi.result == .void)
  let [.ptr base false] := abi.inputs | none
  return base

end Vive.Core.Foreign
