-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs.Forwarding
import Vive.Core.Check.SlotNames
import Vive.Core.IR.Operands
import Vive.Core.DeferredIndex
import Vive.Analysis.Indexed
import Vive.Analysis.Membership

namespace Vive.Core.StorageInputs
open ScalarInputs (Formal Forwarding forwardingPlan)

/-- Taking the address normally permits a shared read. An exclusive
    view or a ticket to fill the destination also grants a write. -/
private def writableLoan (d : Proc) : Op → Option Nat
  | .object (.lend dst src ..) | .object (.view dst src ..) | .object (.project dst src ..)
  | .lendOctets dst src | .openWindow ⟨dst,src,_,_,_⟩ =>
    if (Check.slotAt d dst).ty.isExclusiveView then some src else none
  | .destination (.claim _ src _) => some src
  | _ => none

def writes (d : Proc) : Instr → List Nat
  | .step op .. => op.foldOperands (writableLoan d op).toList (fun changed role slot =>
      if role matches .write | .update | .take | .clear then slot :: changed else changed) (fun x _ => x)
  | _ => []

/-- Every declared read gets its own check. Forwarding to a physical
    position without that promise requires inspecting the callee. -/
def uses (ctx : Forwarding p) (d : Proc) : Instr → List Nat
  | .step (.call name _ args _) .. =>
    let promised := ((ctx.find? name).map (·.decl.requiredReadOnly)).getD []
    Analysis.withMembers args.length promised fun read =>
      Analysis.Indexed.filterMap args fun j slot => if read j then none else some slot
  | ins => writes d ins

/-- Follow whole-place actuals through physical calls, recursive groups
    and specializations. At an opaque boundary use the checked header. -/
def violation? (ctx : Forwarding p) (entry : Formal) : Option String :=
  (forwardingPlan p entry ctx).findSome? fun (name,i) => Id.run do
    let q := (ctx.find? name).get!
    let d := q.decl
    let slot := d.args[i]!
    if (slot.binding matches some (.edit _)) || d.takenInputs?.any (·.contains slot.name) then
      return some s!"'{slot.name}' at {d.location} requires exclusive access."
    if d.isMethod || d.nativeLeaf.isSome then
      unless d.requiredReadOnly.contains i || d.valueInputs.contains slot.name do
        return some s!"'{d.sourceName}' does not promise to preserve '{slot.name}'."
    else if let some pc := q.code.findIdx? (fun ins => (writes d ins).contains i) then
      let line := d.body[pc]!
      return some s!"'{line.words.head!}' at {line.location} may write '{slot.name}'."
    return none

/-- Share the set of possible writes and unchecked calls across inputs. -/
def candidates (ctx : Forwarding p) (q : CheckedProc) : Thunk (Option (Std.HashSet Nat)) :=
  deferredIndex fun _ =>
    let ordinary := !q.decl.isMethod && q.decl.nativeLeaf.isNone &&
      (ctx.specializations q.decl.name).isEmpty
    if ordinary then some (Std.HashSet.ofList (q.code.toList.flatMap (uses ctx q.decl))) else none

def review (ctx : Forwarding p) (q : CheckedProc) (i : Nat) (used := candidates ctx q) : Option String :=
  if used.get.any (fun slots => !slots.contains i) then none
  else violation? ctx (q.decl.name,i)

@[inline] def check (ctx : Forwarding p) (q : CheckedProc) (input : Slot) (i : Nat)
    (used := candidates ctx q) : Result Unit := do
  if input.ty.owns then
    if let some cause := review ctx q i used then
      throw s!"{input.location.getD q.decl.location}: input '{input.name}' requires edit. {cause} Declare 'edit {input.name}' to update the caller's place."

end Vive.Core.StorageInputs
