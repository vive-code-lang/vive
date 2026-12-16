-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve.Keys
import Vive.Core.Check.BufferOps
import Vive.Core.IR.StorageMeasure
import Vive.Core.FieldProjection
import Vive.Core.SourceScope

/-! Resolve place projections, references, and cells. -/
namespace Vive.Core.Check

/-- Nominal records retain their declared fields, including len and capacity. -/
def storageMeasure? (ty : Ty) (field : String) : Option StorageMeasure :=
  match field with
  | "len" =>
    match ty with
    | .slots _ | .ref (.slots _) => some .slotsLen
    | .view .. | .array .. | .ref (.array ..) | .owner | .ref .owner
    | .span | .bytes | .mutbytes | .slice _ | .buf _ | .ref (.buf _)
    | .compact _ | .ref (.compact _) => some .len
    | _ => none
  | "capacity" =>
    match ty with
    | .slots _ | .ref (.slots _) => some .slotsCapacity
    | .buf _ | .ref (.buf _) => some .capacity
    | _ => none
  | _ => none

/-- The stride comes from the declared view type, even before a window is opened. -/
def viewStride? (rs : List Record) : Ty → Option (Result Nat)
  | .view _ elem => some ((ObjectShape.layoutOf rs elem).map (·.size))
  | .packedBytes _ fmt => some (.ok fmt.layout.bytes)
  | .bytes | .mutbytes => some (.ok 1)
  | _ => none

/-- An unbound dotted place selects fields through its nearest exposed
    record home. Descriptor queries keep their own separate operands. -/
def OperandScope.projection (d : OperandScope) (name : String) (keys : List String) : String × List String :=
  if Identifier.privateName name && keys.contains "`else`" then (name,keys.map SourceSlots.operandLabel) else
  if !FieldProjection.candidate name || d.contains name then (name,keys) else
  match FieldProjection.path? name (privateRoot := false) with
  | some (root,path) =>
    let (root,path) := FieldProjection.receiver d.contains root path
    let (base,fields) := FieldProjection.home d.contains root path
    if (d.index base).toOption.any (fun i => FieldProjection.acceptsReceiver (d.slot i).ty) then
      (base,fields ++ keys)
    else (name,keys)
  | none => (name,keys)

def resolveReferenceOp (p : Program) (d : OperandScope) (words : List String) : Result Op := do
  let i := d.index
  let w := d.word
  let dst := fun n => d.typed n .word
  let cellBorrow := fun dst source (index : Arg) => do
    let src ← i source
    let .cell elem := (d.slot src).ty.referent | throw "cell.borrow requires an initialized cell"
    return Op.borrowCell (← d.ref dst elem) src index
  match words with
  | (op@"borrow.place") :: dstName :: srcName :: fields | (op@"read.place") :: dstName :: srcName :: fields => do
    let route := d.projection srcName fields
    let src ← i route.1
    let fields := route.2
    let ty := (d.slot src).ty
    if op == "read.place" then
      if let [field] := fields then
        if let some measure := storageMeasure? ty field then return measure.op (← dst dstName) src
        if field == "tag" then
          if let some borrowed := ty.tagAccess? (findDecl? p.records Record.name) d.decl.origin then
            return .scalar (← dst dstName) (.tag src borrowed)
        if field == "stride" then
          if let some stride := viewStride? p.records ty then
            let size ← stride
            unless size < UInt64.size do throw "view stride exceeds a word"
            return .set (← dst dstName) (.lit size.toUInt64)
    let (path,t) ← FieldProjection.resolve p.records d.decl.layoutSite ty fields
    if op == "borrow.place" then
      let target := (d.slot (← i dstName)).ty
      if fields.isEmpty && ty.sharesOctets target then
        return .host (.shareBytes (← d.loan dstName target) src)
      if fields.isEmpty && (ty.isView || ty.isLoanDescriptor || (target matches .slice _)) then
        unless target.acceptsWholeLoan ty do throw s!"cannot lend {ty.spelling} as {target.spelling}"
        return .object (.reborrow (← d.loan dstName target) src)
      return .borrow (← d.ref dstName t) src path
    Requirements.Property.duplicate.check p.records t
    return Op.readPlace (← d.typed dstName t) src t path
  | ["ref.local", a, b] =>
    let src ← i b
    return .borrow (← d.ref a (d.slot src).ty) src {}
  | ["ref.field", a, b, field] =>
    let src ← i b
    let (index, ty) ← FieldProjection.field p.records d.decl.layoutSite (← refElem d src) field
    return .borrow (← d.ref a ty) src ⟨true,[index]⟩
  | ["ref.u8", a, b] => return Op.readPlace (← d.typed a .octet) (← d.typed b (.ref .octet)) .octet ⟨true,[]⟩
  | ["ref.word", a, b] => return Op.readPlace (← dst a) (← d.typed b (.ref .word)) .word ⟨true,[]⟩
  | ["ref.len", a, b] => return .len (← dst a) (← d.typed b (.ref .owner))
  | ["ref.load", a, b, index] => return .load (← dst a) (← d.typed b (.ref .owner)) (← w index)
  | ["cell.from_buffer", dst, src] =>
    let owner ← i src
    return .cellStorage (← d.typed dst (.cell (← bufferElem d owner))) owner true
  | ["cell.new", a, b] =>
    let item ← i b
    return .cellNew (← d.typed a (.cell (d.slot item).ty)) item
  | ["cell.take", a, b] =>
    let item ← i b
    return .cellTake (← d.typed a (.cell (d.slot item).ty)) item
  | ["cell.borrow", a, b] => cellBorrow a b (.lit 0)
  | ["cell.borrow", a, b, x] => cellBorrow a b (← w x)
  | _ => resolveKeyOp p d words

end Vive.Core.Check
