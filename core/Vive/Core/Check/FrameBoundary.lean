-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Core.Check.Live
import Vive.Core.Check.LoanNames
import Vive.Core.IR.ExitMasks
import Vive.Core.Loans.Windows
import Vive.Core.Requirements.Structural

/-! Read a procedure’s declared occupancy and loan origins at entry and both returns. -/
namespace Vive.Core

open Check

private def stateError (d : Proc) (slot : Slot) (want : Bool) : String :=
  let name := (d.sourceSlots.lookup slot.name).getD slot.name
  if name.startsWith "await " then
    if want then s!"'{name}' has no live observation. Await this child only once."
    else s!"This child is still unobserved. Use '{name}' before leaving its scope."
  else if !want && name.startsWith "result " then
    s!"Bind the {name} and return or consume it. Its slot must be vacant here."
  else
    let reason := if want then "is not definitely live (possibly moved, dropped, or uninitialized)" else "must be vacant"
    let label := if name == SourceSlots.anonymousResult then "The " ++ resultLabel slot else s!"'{name}'"
    s!"{label} {reason}"

def Check.requireState (d : Proc) (s : Live) (i : Nat) (want : Bool) : Result Unit := do
  -- Inline both the occupancy read and comparison to avoid boxing the expected state.
  let present := inline s[i]!.present
  unless inline (present == some want) do
    throw (stateError d (slotAt d i) want)

theorem Check.requireState_iff : requireState d s i want = .ok () ↔ s[i]!.present = some want := by
  simp only [requireState]
  split <;> simp_all [pure,Except.pure]

@[inline] def Check.entrySlot (d : Proc) (slot : Slot)
    (read : {f : LoanReader // f = declaredLoan d} := ⟨_,rfl⟩) : Result SlotState := do
  if !slot.live then return .vacant
  if let some origins := slot.origins then
    let loan ← (read.val origins).mapError fun e =>
      s!"{slot.location.getD d.location}: {e} (initial loan of '{slot.name}' in procedure '{d.sourceName}')"
    return .loan loan
  return .live

@[inline] def Check.checkReturnOrigin (d : Proc) (s : Live) (i : Nat) (arg : Slot) (want : Bool)
    (records : List Record) (names : LoanNames d := {}) : Result Unit := do
  if let some named := arg.origins then
    let expected ← names.resolve named
    if want && s[i]! != .loan expected then
      let homes := WindowHomes.ofSlots names.slot records
      if arg.ty.isWindow && homes.accepts arg.ty.isWindow s expected.roots i then
        for j in s[i]!.parents do
          let parent := names.slot j
          if parent.ty.isExclusiveView && parent.origins.isSome then
            throw s!"{resultLabel arg} still borrows mutable {resultLabel parent}"
      else
        throw (wrongOrigin arg named)

/-- Frame positions of locals that must be vacant on either return, in declaration order. -/
def Check.returnLocals (d : Proc) : List Nat :=
  let base := d.args.length
  Analysis.Indexed.filterMap d.locals fun j slot =>
    if slot.canForget || slot.byteSource.isSome then none else some (base+j)

structure Check.ReturnArg where
  index : Nat
  slot : Slot
  live : Bool

structure Check.ReturnPlan where
  locals : List Nat
  yes : Thunk (Array ReturnArg)
  no : Thunk (Array ReturnArg)

/-- The expected state of each formal is the same at every use of
    an exit. Only prepare an exit when the checker reaches it. -/
def Check.returnPlan (d : Proc) : ReturnPlan :=
  -- Each formal can be queried on both ordinary exits.
  let states := fun ok => Thunk.mk fun _ =>
    d.withExitMask ok (2 * d.args.length) fun kept =>
      d.args.toArray.mapIdx fun i a => ReturnArg.mk i a (kept a.name)
  ⟨returnLocals d,states true,states false⟩

def Check.ReturnPlan.formals (plan : ReturnPlan) (ok : Bool) :=
  (if ok then plan.yes else plan.no).get

theorem Check.returnPlan_formals (d : Proc) (ok : Bool) :
    (returnPlan d).formals ok = d.args.toArray.mapIdx fun i a => ReturnArg.mk i a (d.liveOnExit ok a) := by
  cases ok <;> rfl

def Check.checkReturn (d : Proc) (s : Live) (ok : Bool) (records : List Record := [])
    (plan : {p : ReturnPlan // p = returnPlan d} := ⟨_,rfl⟩) (names : LoanNames d := {}) : Result Unit := do
  for arg in plan.val.formals ok do
    inline (requireState d s arg.index arg.live)
    checkReturnOrigin d s arg.index arg.slot arg.live records names
  for i in plan.val.locals do inline (requireState d s i false)

end Vive.Core
