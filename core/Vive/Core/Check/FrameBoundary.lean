-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Core.Check.Live
import Vive.Core.Check.SlotNames
import Vive.Core.Loans.Homes
import Vive.Core.Requirements.Structural

/-! Read a procedure’s declared occupancy and loan origins at entry and both returns. -/
namespace Vive.Core

open Check

def Check.requireState (d : Proc) (s : Live) (i : Nat) (want : Bool) : Result Unit := do
  unless s[i]!.present == some want do
    let reason := if want then "is not definitely live (possibly moved, dropped, or uninitialized)" else "must be vacant"
    throw s!"'{(slotAt d i).name}' {reason}"

theorem Check.requireState_iff : requireState d s i want = .ok () ↔ s[i]!.present = some want := by
  unfold requireState
  split <;> simp_all [pure,Except.pure]

def Check.declaredLoan (d : Proc) (origins : LoanOrigin String) : Result (LoanOrigin Nat (Option Nat)) :=
  origins.mapM (slotIndex d) (fun _ => none)

@[inline] def Check.entrySlot (d : Proc) (slot : Slot) : Result SlotState := do
  if !slot.live then return .vacant
  if let some origins := slot.origins then
    let loan ← (declaredLoan d origins).mapError fun e =>
      s!"{slot.location.getD d.location}: {e} (initial loan of '{slot.name}' in procedure '{d.sourceName}')"
    return .loan loan
  return .live

def Check.checkReturnOrigin (d : Proc) (s : Live) (ok : Bool) (i : Nat) (arg : Slot) (records : List Record) : Result Unit := do
  if let some named := arg.origins then
    let expected ← declaredLoan d named
    if d.liveOnExit ok arg && s[i]! != .loan expected then
      let homes := WindowHomes.ofSlots (slotAt d) records
      if arg.ty.isWindow && homes.accepts arg.ty.isWindow s expected.roots i then
        for j in s[i]!.parents do
          let parent := slotAt d j
          if parent.ty.isExclusiveView && parent.origins.isSome then
            throw s!"result '{arg.name}' still borrows mutable result '{parent.name}'"
      else
        throw s!"reference result '{arg.name}' must derive from '{String.intercalate "|" named.roots}'"

/-- Local positions that must be vacant on either return, in declaration order. -/
def Check.returnLocals (d : Proc) : List Nat :=
  Analysis.Indexed.filterMap d.locals fun (slot,j) =>
    if slot.canForget || slot.byteSource.isSome then none else some j

structure Check.ReturnPlan where
  locals : List Nat
  yes : Thunk (List (Slot × Bool))
  no : Thunk (List (Slot × Bool))

/-- The expected state of each formal is the same at every use of
    an exit. Only prepare an exit when the checker reaches it. -/
def Check.returnPlan (d : Proc) : ReturnPlan :=
  let states := fun ok => Thunk.mk fun _ =>
    let names := d.exitNames ok
    d.args.map fun a => (a,names.contains a.name)
  ⟨returnLocals d,states true,states false⟩

def Check.ReturnPlan.formals (plan : ReturnPlan) (ok : Bool) :=
  (if ok then plan.yes else plan.no).get

theorem Check.returnPlan_formals (d : Proc) (ok : Bool) :
    (returnPlan d).formals ok = d.args.map fun a => (a,d.liveOnExit ok a) := by
  simp only [returnPlan,ReturnPlan.formals,Proc.exitNames_contains]
  cases ok <;> rfl

def Check.checkReturn (d : Proc) (s : Live) (ok : Bool) (records : List Record := [])
    (plan : {p : ReturnPlan // p = returnPlan d} := ⟨_,rfl⟩) : Result Unit := do
  let mut i := 0
  for (arg,want) in plan.val.formals ok do
    requireState d s i want
    checkReturnOrigin d s ok i arg records
    i := i + 1
  for j in plan.val.locals do requireState d s (i+j) false

end Vive.Core
