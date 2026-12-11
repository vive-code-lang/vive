-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Zipped
import Vive.Core.Aliases
import Vive.Surface.Package.Resolve
import Vive.Surface.Package.Slots
import Vive.Surface.Package.Ranges

/-! Build physical positions and their numeric range contracts in
    source parameter order. Resident origins refer to primary labels. -/
namespace Vive.Surface.Package.Plan

open Allocation (Slots)
open Vive.Compiler.Package (WordContract)

structure Arguments where
  slots : Slots
  groups : Array (Array String) := #[]
  live : Array String := #[]
  consumed : Array String := #[]
  contracts : Array WordContract := #[]
  ownerViews : Array Nat := #[]

def inputMode (mode : ParamMode) (carrier : String) : Source.SlotMode :=
  if mode == .edit then .edit
  else if mode == .value && carrier == "word" then .value else .place

def argument (env : TypeEnv) (ty : FunctionType) (loans : Array ResidentInput)
    (args : Arguments) (i : Nat) (param : String × Ty) (mode : ParamMode) : Arguments :=
  let (name,t) := param
  let origin := (loans.find? (·.residentInput == i)).map (fun loan => ty.params[loan.parentInput]!.1)
  let (carrier,borrow) := Layout.inputCarrier env t mode origin
  let first := args.slots.formals.size
  let (slots,names) := args.slots.group name carrier (Layout.carrierCount env t) true (inputMode mode carrier)
  {slots, groups := args.groups.push names,
   ownerViews := if borrow then args.ownerViews.push i else args.ownerViews,
   live := if mode == .take then args.live else args.live ++ names,
   consumed := if mode == .take then args.consumed ++ names else args.consumed,
   contracts := args.contracts ++ ranges env t first "entry"}

def arguments (env : TypeEnv) (ty : FunctionType) (symbol : String) :=
  let loans := env.residentInputs.getD symbol #[]
  Analysis.Zipped.foldlArrayIdx ty.params ty.modes {slots := Allocation.reserve ty.params} (argument env ty loans)

structure ResultSlots where
  slots : Slots
  outputs : Array String := #[]
  yes : Array String := #[]
  no : Array String := #[]
  projections : Array ExitProjection := #[]
  contracts : Array WordContract := #[]
  producer : Option Provider.CallPlan := none

/-- A tagged or scalar return occupies one fresh group on success. -/
def single (env : TypeEnv) (t : Ty) (start : Slots) : ResultSlots :=
  let first := start.formals.size
  let (slots,outputs) := start.result (Layout.carriers env t)
  {slots, outputs, yes := outputs, contracts := ranges env t first "ok"}

/-- Acquisition lends one slot on success. The refusal carries a singleton. -/
def acquire (env : TypeEnv) (args : Arguments) (ty : FunctionType) (symbol site role : String) : Result ResultSlots := do
  let resident := env.residents[role]!
  let parent := ty.params[resident.parentInput]!.1
  let .result _ err := ty.result | throw s!"{site}: missing resident result"
  let refused := (env.domain err).get!.lower % (2^64)
  let formals := args.slots.formals
  let raw ← formals.mapM fun formal => do
    let t ← Core.parseTy [] formal.type.get!
    return {name := formal.name, ty := t, entry := true, ok := true, err := true, loanFrom := none : Provider.Formal}
  let (slots,output) := args.slots.add {name := "result0", type := some (resident.carrier ++ "@" ++ parent), live := false}
  let raw := raw.push {name := output, ty := ← Core.parseTy [] resident.carrier, entry := false,
                       ok := true, err := false, loanFrom := some parent}
  let loan := Provider.ResidentPlan.mk role resident.parentInput resident.parentInput formals.size
  let producer : Option Provider.CallPlan := some {
    callee := symbol, formals := raw, inputs := Array.range formals.size,
    ownerViews := args.ownerViews, resident := some loan, ok := {outputs := #[loan.output]}, err := {singleton := some refused.toNat}}
  return {slots, outputs := #[output], yes := #[output], producer}

end Vive.Surface.Package.Plan
