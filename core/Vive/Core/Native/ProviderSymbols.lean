-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Word
import Vive.Core.Optimize.Entries
import Vive.Core.Foreign.Profile
import Vive.Core.Native.HostABI.Interface
import Vive.Core.Native.Prepare

namespace Vive.Core.Native

private def usesGeneratedSymbol (frames : Frames) (w : Optimizer.Workers.Frame) (base symbol : String) : Bool := Id.run do
  if symbol == base || (w.proc.decl.callback.isSome && symbol == base ++ "_callback") then return true
  if symbol == base ++ "_fp_expr" then
    return match w.proc.decl.nativeLeaf with
      | some (.ambient (.expressionCall ..)) | some (.ambient (.expressionGroup ..)) => true
      | _ => false
  if (Parallel.gates w.proc).any (fun pc =>
    let name := base ++ "_joined_" ++ toString pc
    symbol == name || symbol == name ++ "_frame") then return true
  if symbol == base ++ "_body" then return frames.privateBanks.contains w.proc.decl.name
  if symbol == base ++ "_reserved" then return frames.reserves w.proc.decl.name
  if symbol == base ++ "_finite" then return w.finiteRow.isSome
  if symbol == base ++ "_full" then return w.stores.isSome
  if symbol == base ++ "_checked" then return w.checkedInputs.isSome
  return symbol == base ++ "_range" && !w.ranges.guarded.isEmpty

/-- Ambient workers use IEEE runtime names independently of ordinary entry admission. -/
def Lowering.usesIeeeRuntime (l : Lowering) : Bool :=
  l.fpEnvironment || l.graph.procs.any (fun q => q.decl.nativeLeaf matches some (.ambient _))

def providerParams (p : Checked) (d : Proc) : Result (List Foreign.Param) := do
  let param := fun s => Foreign.checkedParam d s p.records
  match d.callback with
  | none => d.args.mapM param
  | some (name,_) => do
    let cb ← p.procedure name
    let fields := (cb.decl.args.drop d.callbackWidth).map fun s => (s.ty,s.methodMode)
    return Foreign.Param.callback fields :: (← (d.args.drop d.callbackWidth).mapM param)

def usesHeaderRead (proc : Proc) :=
  proc.foreignSymbol.any (fun symbol => (Foreign.HeaderRead.parse? symbol).isSome)

def providerOf (p : Checked) (proc : CheckedProc) : Result (Option (String × Provider)) :=
  if proc.decl.cCall?.any (·.function?.isSome) || (Foreign.callbackBase? proc.decl).isSome || usesHeaderRead proc.decl then .ok none else
  match proc.decl.nativeLeaf with
  | some (.external symbol) => (providerParams p proc.decl).map fun ps => some (symbol,Provider.ofCall proc.decl ps)
  | _ => .ok none

/-- C provider signatures of all selected direct foreign leaves. -/
def providerCalls (p : Checked) : Result (List (String × Provider)) :=
  p.procs.filterMapM (providerOf p)

/-- The typedefs shared with the C worker through vive_core.h and the
    standard integer types used in its ABI. -/
private def runtimeTypes : List String :=
  ["bool", "size_t", "uintptr_t", "int8_t", "int16_t", "int32_t", "int64_t",
   "uint8_t", "uint16_t", "uint32_t", "uint64_t",
   "vv_span", "vv_slice", "vv_bytes", "vv_mutbytes", "vv_buffer", "vv_slots", "vv_slot_state",
   "vv_slot_loan", "vv_slot_loan_bind", "vv_buffer_loan", "vv_buffer_loan_bind",
   "vv_product_words", "vv_owner", "vv_addr_range", "vv_compact", "vv_live_run", "vv_buffer_state"]

def Layout.typeNames (l : Layout) : List String := runtimeTypes ++ l.types.map l.ctype

private def runtimeFunctions : List String :=
  ["vv_clz64", "vv_ctz64", "vv_pack_flags", "vv_byte_mismatch", "vv_byte_word_mismatch",
   "vv_slots_find", "vv_slots_mask", "vv_fill_uniform", "vv_fill_ends"]

/-- Prototypes must be usable alongside the selected C declarations. -/
def Lowering.providerRule (l : Lowering) (exported : String) : String → Provider → Result Unit :=
  let p := l.graph
  let isEntry := (p.entryIndex exported).contains
  let namePrefix := l.layout.namePrefix
  let generated := Thunk.mk fun _ => l.workerFrames.zip (p.procs.map (l.symbol ·.decl.name))
  let usesIeeeRuntime := Thunk.mk fun _ => l.usesIeeeRuntime
  let types := Thunk.mk fun _ => Std.HashSet.ofList l.layout.typeNames
  fun symbol shape => do
    -- A header call uses the declaration already supplied by pthread.h.
    if shape != .header && symbol.startsWith "pthread_" && p.procs.any (fun q => Parallel.hasGate q || q.decl.threadSafeForeign) then
      throw s!"foreign C symbol '{symbol}' conflicts with the concurrent POSIX runtime"
    if isEntry symbol then
      throw s!"foreign C symbol '{symbol}' conflicts with the public export symbol"
    if fpRuntimeSymbol symbol && usesIeeeRuntime.get then
      throw s!"foreign C symbol '{symbol}' conflicts with the scalar runtime"
    if runtimeFunctions.contains symbol ||
        l.widths.any (fun width => C.signedShiftName namePrefix width == symbol) ||
        l.lanes.any (fun (op,width) => C.laneName namePrefix op width == symbol) ||
        (symbol.startsWith namePrefix && generated.get.any fun (w, base) => usesGeneratedSymbol l.frames w base symbol) then
      throw s!"foreign C symbol '{symbol}' conflicts with a generated procedure symbol"
    if types.get.contains symbol then
      throw s!"foreign C symbol '{symbol}' conflicts with a C type name"

/-- Keep one declaration per provider in discovery order. A repeated
    symbol must agree on its complete C parameter roles. -/
@[specialize] def Provider.collect (check : String → Provider → Result Unit) :
    List (String × Provider) → List (String × Provider) → Result (List (String × Provider))
  | [], seen => .ok seen.reverse
  | (symbol,shape)::rest, seen => do
    check symbol shape
    if let some prior := seen.lookup symbol then
      unless prior == shape do
        throw s!"foreign C symbol '{symbol}' has incompatible foreign parameter types"
      collect check rest seen
    else collect check rest ((symbol,shape)::seen)

def checkForeignSymbols (l : Lowering) (exported : String) : Result (List (String × Provider)) := do
  let calls ← providerCalls l.graph
  Provider.collect (l.providerRule exported) (calls ++ l.layout.storageProviders) []

end Vive.Core.Native
