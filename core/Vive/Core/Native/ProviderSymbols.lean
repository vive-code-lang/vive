-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Entries
import Vive.Core.Foreign.Profile
import Vive.Core.Native.HostABI.Interface
import Vive.Core.Native.HostABI.Symbols
import Vive.Core.Native.Prepare

namespace Vive.Core.Native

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
   "vv_slot_loan", "vv_buffer_loan",
   "vv_word_workspace", "vv_product_words", "vv_owner", "vv_addr_range", "vv_compact", "vv_live_run", "vv_buffer_state"]

def Layout.typeNames (l : Layout) : List String := runtimeTypes ++ l.types.map l.ctype

/-- Only a provider in the `vv_` namespace can shadow a public alias or a method table. -/
private def Layout.publicTypes (l : Layout) : Std.HashSet String :=
  let aliases := Object.aliases l l.types fun name _ => name
  l.types.foldl (fun names t =>
    if Foreign.isInterface (l.products[·]?) t then names.insert (tableName (l.ctype t))
    else names) (Std.HashSet.ofList aliases)

/-- Every unit shares the runtime types. Extend that set with its own layout. -/
def Layout.typeIndex (l : Layout) : Std.HashSet String :=
  runtime.insertMany (l.types.map l.ctype)
where
  runtime : Std.HashSet String := Std.HashSet.ofList runtimeTypes

private def runtimeFunctions : List String :=
  ["vv_clz64", "vv_ctz64", "vv_pack_flags", "vv_byte_mismatch", "vv_byte_word_mismatch",
   "vv_slots_find", "vv_slots_mask", "vv_fill_uniform", "vv_fill_ends"]

/-- Build the entry index once and resolve type names and the IEEE environment on demand. -/
structure ProviderRule where
  lowering : Lowering
  entries : EntryIndex
  types : Thunk (Std.HashSet String)
  publicTypes : Thunk (Std.HashSet String)
  ieee : Thunk Bool

def Lowering.providerRule (l : Lowering) (exported : String) : ProviderRule where
  lowering := l
  entries := l.graph.entryIndex exported
  types := Thunk.mk fun _ => l.layout.typeIndex
  publicTypes := Thunk.mk fun _ => l.layout.publicTypes
  ieee := Thunk.mk fun _ => l.usesIeeeRuntime

/-- Prototypes must be usable alongside the selected C declarations. -/
def ProviderRule.check (rule : ProviderRule) (symbol : String) (shape : Provider) : Result Unit := do
  let l := rule.lowering
  -- A header call uses the declaration already supplied by pthread.h.
  if shape != .header && symbol.startsWith "pthread_" && l.graph.procs.any (fun q => Parallel.hasGate q || q.decl.threadSafeForeign) then
    throw s!"foreign C symbol '{symbol}' conflicts with the concurrent POSIX runtime"
  if rule.entries.contains symbol then
    throw s!"foreign C symbol '{symbol}' conflicts with the public export symbol"
  if !(shape matches .cleanup _) && HostABI.runtimeSymbol symbol then
    throw s!"foreign C symbol '{symbol}' is reserved by the native runtime"
  if fpRuntimeSymbol symbol && rule.ieee.get then
    throw s!"foreign C symbol '{symbol}' conflicts with the scalar runtime"
  let helpers := ["vv_slot_loan_bind", "vv_buffer_loan_bind",
    "vv_word_workspace_dispose", "vv_slot_state_dispose", "vv_buffer_state_dispose"]
  if runtimeFunctions.contains symbol || (shape != .header && helpers.contains symbol) then
    throw s!"foreign C symbol '{symbol}' conflicts with a generated procedure symbol"
  if rule.types.get.contains symbol || ("vv_".isPrefixOf symbol && rule.publicTypes.get.contains symbol) then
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

def checkForeignSymbols (l : Lowering) (exported : String) :
    Result (List (String × Provider)) := do
  let calls ← providerCalls l.graph
  let rows := calls ++ l.layout.storageProviders
  if rows.isEmpty then return []
  Provider.collect (l.providerRule exported).check rows

end Vive.Core.Native
