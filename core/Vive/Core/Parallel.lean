-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Uses
import Vive.Core.Parallel.Grants

namespace Vive.Core.Parallel

open Vive.Core.Requirements (Use)

def transported (q : CheckedProc) : List Use :=
  if q.decl.foreignMode == .transport then q.decl.args.filterMap fun a =>
    match a.ty with
    | .buf t => some ⟨.property .mobile t,q.decl.location,.direct "transported element",none⟩
    | _ => none
  else []

def restrictions (q : CheckedProc) : List Use := Id.run do
  let mut uses := []
  if q.decl.deadlockFree then
    let self := ProcInstance.mk q.decl.name (q.decl.params.map Ty.var)
    uses := ⟨.restricted self .deadlockFree,q.decl.location,.direct "deadlock_free",none⟩ :: uses
  for line in q.decl.body, pc in [:q.code.size] do
    if let some limit := line.effectLimit then
      if let .step (.call n types ..) .. := q.code[pc]! then
        uses := ⟨.restricted ⟨n,types⟩ (.allows limit),line.location,.direct "restricted call",none⟩ :: uses
    if line.isolatedCall then
      if let .step (.call n types ..) .. := q.code[pc]! then
        uses := ⟨.isolated ⟨n,types⟩, line.location, .direct "isolated call", none⟩ :: uses
  return uses

@[inline] def capture (location : String) (input : Bool) (a formal : Slot) : Option Use := Id.run do
  -- A plain byte-view input keeps its caller slot and outstanding loans
  -- across both exits. It borrows for the duration of the join.
  if formal.live && formal.origins.isNone && formal.ty.isByteView && a.ty.isByteView then return none
  if let .ref (.destinations t) := a.ty then
    return some ⟨.property .mobile t,location,.direct s!"parallel destination '{a.name}'",none⟩
  if (input || (a.byteSource matches some (.input _))) && a.live && (a.ty.isMemoryView || a.ty.isTypedView) then return none
  let goal := match a.ty with
    | .ref t | .slice t => if formal.live && formal.origins.isNone then .property .sharedElement t else .property .mobile a.ty
    | _ => Requirements.Predicate.property .mobile a.ty
  return some ⟨goal,location,.direct s!"parallel slot '{a.name}'",none⟩

/-- Accumulate in reverse order while pairing actuals and formals. -/
def addCaptures (loc : String) (arity : Nat) (slots : Array Slot) (acc : List Use) : List Nat → List Slot → List Use
  | i::is, formal::fs =>
    let more := match capture loc (i < arity) slots[i]! formal with
      | some use_ => use_ :: acc
      | none => acc
    addCaptures loc arity slots more is fs
  | _, _ => acc

def workerUses (p : Checked) (loc : String) (arity : Nat) (slots : Array Slot) (acc : List Use) (arm : Arm) : Result (List Use) := do
  let some worker := p.findProc? arm.name | throw s!"{loc}: unknown parallel worker '{arm.name}'"
  let uses := ⟨.workerSafe ⟨arm.name,arm.types⟩,loc,.direct "parallel worker",none⟩ :: acc
  return addCaptures loc arity slots uses arm.slots worker.decl.args

def gateUses (p : Checked) (q : CheckedProc) (arity : Nat) (slots : Array Slot) (acc : List Use) (pc : Nat) : Result (List Use) := do
  let loc := q.decl.body[pc]!.location
  let s ← (site q pc).mapError fun e => s!"{loc}: {e}"
  (Grant.check p q s).mapError fun e => s!"{loc}: {e}"
  let left ← workerUses p loc arity slots acc s.left
  workerUses p loc arity slots left s.right

/-- Worker effects and frame origins decide which arguments must cross a worker
    boundary. Generic calls propagate these predicates through the common graph. -/
def requirements (p : Checked) (q : CheckedProc) : Result (List Use) := do
  let pcs := gates q
  let initial := restrictions q
  let uses ← if pcs.isEmpty then pure initial else
    pcs.foldlM (gateUses p q q.decl.args.length q.decl.slots.toArray) initial
  return transported q ++ uses.reverse

end Vive.Core.Parallel
