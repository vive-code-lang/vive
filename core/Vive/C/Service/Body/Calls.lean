-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Objects.Context

/-!
# Actual addresses in a service call

Pointer parameters use the caller's cell. Value parameters and locals
have fresh automatic storage. A bank vector is separate from the
data arguments, so exchanges operate on the addressed rows. Returns
discard the automatic range of a completed activation when it is at
the end of the store. Other live threads keep stable addresses.
-/
namespace Vive.C.Service.Body
open Mapped.Body (CType)

inductive Passing where
  | address (loc : Storage.Location)
  | value (x : Datum)
  | argument (val : Storage.Value)

def Actual.pass (a : Active) : Actual → Option Passing
  | .reference i => do return .address (← a.frame.at? i)
  | .projected t => do
    let ctx := Objects.context false a.frame
    let (ptr,_,trace) ← (ctx.val (Storage.evaluate ctx t)).run (a.world,{})
    guard (!trace.library && trace.history.all (!·.write))
    return .argument ptr
  | .read i => do return .value (← get a.world a.frame i)
  | .value x => do return .value (.word (← eval a.frame a.world x))

def Banks.pass (frame : Frame) : Banks → Option (Option (List Nat))
  | .none => some Option.none
  | .tail i => do
    guard (i ≤ frame.banks.length)
    return some (frame.banks.drop i)
  | .vector xs => do return some (← xs.mapM fun i => frame.banks[i]?)

def adapt (ts : Storage.Types) (formal : Mapped.Body.Variable) : Passing → Option Passing
  | .argument v => do
    let ty := storageType formal.ty
    if formal.pointer then return .address (← (← v.convert ts (.ptr ty false)).asPointer)
    return .value (← Datum.unpack ts ty (← Storage.encode ts ty v))
  | x => some x

def referenced (ts : Storage.Types) : Passing → Option Storage.Access
  | .address l => l.access ts true
  | .value _ | .argument _ => none

abbrev Homes := Std.HashMap Nat Storage.Location × Array (Option Datum)

def Function.parameter (fn : Function) (serial : Nat) (homes : Homes)
    (arg : Mapped.Body.Variable × Passing) : Option Homes := do
  let (refs,cells) := homes
  let (formal,x) := arg
  match x with
  | .argument _ => none
  | .address address =>
    guard (formal.pointer && !address.readOnly && fn.types.same (storageType formal.ty) address.ty)
    return (refs.insert formal.slot address,cells)
  | .value v =>
    guard (!formal.pointer && v.hasType formal.ty)
    let loc ← Objects.automatic fn.types (storageType formal.ty) cells.size serial
    return (refs.insert formal.slot loc,cells.push (some v))

def Function.declare (fn : Function) (serial : Nat) (homes : Homes) (x : Mapped.Body.Variable) : Option Homes := do
  let (refs,cells) := homes
  let loc ← Objects.automatic fn.types (storageType x.ty) cells.size serial
  return (refs.insert x.slot loc,cells.push ((fn.literals.lookup x.slot).map Datum.bytes))

def Definitions.bindArgs (defs : Definitions) (name : String) (w : World) (args : List Passing)
    (rows : Option (List Nat)) (reserved : Option UInt64) (seen : Local) : Option Active := do
  let fn ← find? defs name
  guard (fn.proc.params.length == args.length && fn.banked == rows.isSome)
  let args ← (fn.proc.params.zip args).mapM (fun (formal,a) => adapt fn.types formal a)
  guard (decide ((args.filterMap (referenced fn.types)).Pairwise (fun p q => p.together q = true)))
  let homes ← (fn.proc.params.zip args).foldlM (fn.parameter w.serial) ({},w.cells)
  let (refs,cells) ← fn.proc.locals.foldlM (fn.declare w.serial) homes
  let reservedTemps := Array.replicate fn.tempCount none
  let banks := (rows.getD []).take args.length
  guard (!fn.banked || (banks.length == args.length && banks.all (· < w.rows.size)))
  let base := reserved.getD w.nextBank
  let fresh := Vive.C.Service.Banks.initial base fn.privateRows
  let nextBank := if reserved.isSome then w.nextBank else base + fn.privateCount.toUInt64
  let bankIds := banks ++ List.range' w.rows.size fn.privateRows
  let frame : Frame := {
    fn, next := fn.proc.entry, refs, banks := bankIds
    base := w.cells.size, endCell := cells.size + fn.tempCount, rowBase := w.rows.size}
  let life := w.life ++ Array.replicate (cells.size-w.cells.size) w.serial ++ Array.replicate fn.tempCount 0
  let serial := if w.cells.size == cells.size then w.serial else w.serial+1
  return {frame,seen,world := {w with cells := cells ++ reservedTemps,life,serial,rows := w.rows ++ fresh.toArray,nextBank}}

/-- Resolve a child's actuals without pushing the current continuation.
A fork may supply the first identity from an already reserved pair. -/
def Definitions.enter (defs : Definitions) (caller : Active) (site : Call) (reserved : Option UInt64)
    (seen : Local) : Option Active := do
  let args ← site.args.mapM (Actual.pass caller)
  let banks ← site.rows.pass caller.frame
  defs.bindArgs site.symbol caller.world args banks reserved seen

def invoke (defs : Definitions) (caller : Active) (site : Call) : Option Status := do
  let callee ← defs.enter caller site none caller.seen
  let saved := Caller.mk caller.frame site caller.seen
  return .active {callee with callers := saved::caller.callers}

private def publicType : InitialSlot → CType
  | .word _ => .word
  | .owner => .owner

def Definitions.start (defs : Definitions) (input : Inputs) : Option Active := do
  let fn ← find? defs input.call.symbol
  let args ← input.call.slots.mapM fun i => do
    let ty := storageType (publicType (← input.slots[i]?))
    return Passing.address (← Objects.automatic fn.types ty i 1)
  defs.bindArgs input.call.symbol (setup input) args input.call.banks none {}

def Frame.close (f : Frame) (w : World) : World :=
  let cells := if f.endCell == w.cells.size then w.cells.extract 0 f.base else w.cells
  let rows := if f.rowBase+f.fn.privateRows == w.rows.size then w.rows.extract 0 f.rowBase else w.rows
  let life := if f.endCell == w.cells.size then w.life.extract 0 f.base else
    (List.range' f.base (f.endCell-f.base)).foldl (fun ls i => ls.set! i 0) w.life
  {w with cells,rows,life}

def Call.target (site : Call) (code : Int) : String :=
  if code = 0 then site.no else if code < 0 then site.fault.getD site.yes else site.yes

def Function.convert (fn : Function) (code : Int) := if fn.signed || code == 0 then code else 1

def leave (code : Int) (seen : Local) (w : World) : List Caller → Status
  | [] => .returned code seen w
  | k::ks =>
    let tls := if k.site.restoreFIFO then k.seen else seen
    if k.site.tail then leave (k.frame.fn.convert code) tls (k.frame.close w) ks else
      .active {frame := {k.frame with next := k.site.target code},seen := tls,world := w,callers := ks}

def ret (a : Active) (code : Int) : Status :=
  leave (a.frame.fn.convert code) a.seen (a.frame.close a.world) a.callers

end Vive.C.Service.Body
