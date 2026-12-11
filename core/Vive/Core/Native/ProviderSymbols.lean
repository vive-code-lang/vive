-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Word
import Vive.Core.Optimize.Entries
import Vive.Core.Foreign.Profile
import Vive.Core.Native.HostABI.Interface
import Vive.Core.Native.HostABI.Symbols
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

/-- Every unit shares the runtime types. Extend that set with its own layout. -/
def Layout.typeIndex (l : Layout) : Std.HashSet String :=
  runtime.insertMany (l.types.map l.ctype)
where
  runtime : Std.HashSet String := Std.HashSet.ofList runtimeTypes

private def runtimeFunctions : List String :=
  ["vv_clz64", "vv_ctz64", "vv_pack_flags", "vv_byte_mismatch", "vv_byte_word_mismatch",
   "vv_slots_find", "vv_slots_mask", "vv_fill_uniform", "vv_fill_ends"]

/-- Build the entry index once. Most providers never need the generated
    worker names or the IEEE environment, so resolve those on demand. -/
structure ProviderRule where
  lowering : Lowering
  frameRuntime : Bool
  entries : EntryIndex
  types : Thunk (Std.HashSet String)
  generated : Thunk (List (Optimizer.Workers.Frame × String))
  ieee : Thunk Bool

def Lowering.providerRule (l : Lowering) (exported : String) (frameRuntime : Bool) : ProviderRule where
  lowering := l
  frameRuntime
  entries := l.graph.entryIndex exported
  types := Thunk.mk fun _ => l.layout.typeIndex
  generated := Thunk.mk fun _ => l.workerFrames.zip (l.graph.procs.map (l.symbol ·.decl.name))
  ieee := Thunk.mk fun _ => l.usesIeeeRuntime

/-- Prototypes must be usable alongside the selected C declarations. -/
def ProviderRule.check (rule : ProviderRule) (symbol : String) (shape : Provider) : Result Unit := do
  let l := rule.lowering
  let namePrefix := l.layout.namePrefix
  -- A header call uses the declaration already supplied by pthread.h.
  if shape != .header && symbol.startsWith "pthread_" && l.graph.procs.any (fun q => Parallel.hasGate q || q.decl.threadSafeForeign) then
    throw s!"foreign C symbol '{symbol}' conflicts with the concurrent POSIX runtime"
  if rule.entries.contains symbol then
    throw s!"foreign C symbol '{symbol}' conflicts with the public export symbol"
  if shape != .header && HostABI.runtimeSymbol symbol rule.frameRuntime then
    throw s!"foreign C symbol '{symbol}' is reserved by the native runtime"
  if fpRuntimeSymbol symbol && rule.ieee.get then
    throw s!"foreign C symbol '{symbol}' conflicts with the scalar runtime"
  if runtimeFunctions.contains symbol ||
      l.widths.any (fun width => C.signedShiftName namePrefix width == symbol) ||
      l.lanes.any (fun (op,width) => C.laneName namePrefix op width == symbol) ||
      (symbol.startsWith namePrefix && rule.generated.get.any fun (w, base) => usesGeneratedSymbol l.frames w base symbol) then
    throw s!"foreign C symbol '{symbol}' conflicts with a generated procedure symbol"
  if rule.types.get.contains symbol then
    throw s!"foreign C symbol '{symbol}' conflicts with a C type name"

/-- Keep one declaration per provider in discovery order. A repeated
    symbol must agree on its complete C parameter roles. -/
@[inline] def Provider.collect (check : String → Provider → Result Unit) (rows : List (String × Provider))
    (category := "foreign parameter types") : Result (List (String × Provider)) :=
  go check category rows [] {}
where
  @[specialize] go (check : String → Provider → Result Unit) (category : String) :
      List (String × Provider) → List (String × Provider) → Std.HashMap String Provider →
      Result (List (String × Provider))
    | [], seen, _ => .ok seen.reverse
    | (symbol,shape)::rest, seen, names => do
      match names[symbol]? with
      | some prior =>
        if prior == shape then go check category rest seen names
        else
          check symbol shape
          throw s!"foreign C symbol '{symbol}' has incompatible {category}"
      | none =>
        check symbol shape
        go check category rest ((symbol,shape)::seen) (names.insert symbol shape)

def checkForeignSymbols (l : Lowering) (exported : String) (frameRuntime := l.frames.runtime) :
    Result (List (String × Provider)) := do
  let calls ← providerCalls l.graph
  let rows := calls ++ l.layout.storageProviders
  if rows.isEmpty then return []
  Provider.collect (l.providerRule exported frameRuntime).check rows

end Vive.Core.Native
