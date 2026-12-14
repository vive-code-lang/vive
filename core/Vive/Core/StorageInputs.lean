-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs.Forwarding
import Vive.Core.IR.Operands
import Vive.Core.IR.StoredTypes
import Vive.Core.IR.TypeTraversal
import Vive.Core.DeferredIndex
import Vive.Analysis.Indexed
import Vive.Analysis.Membership

namespace Vive.Core.StorageInputs
open ScalarInputs (Formal Forwarding forwardingPlan)

structure Arenas where
  fields : Thunk Bool
  layouts : Thunk (Std.HashMap String Record)

private def arena (t : Ty) := t matches .destinations _

def Arenas.ofChecked (p : Checked) : Arenas :=
  ⟨deferredIndex fun _ => p.records.any fun r => r.fields.any fun f => f.ty.anyTerm arena,
   deferredIndex fun _ => Record.byName p.records⟩

/-- A shared reference can reserve a destination, even through a
    stored field. Phantom type arguments grant no such access. -/
def Arenas.contains (a : Arenas) (t : Ty) : Bool :=
  let explicit := t.anyTerm arena
  if t.anyTerm (· matches .named ..) then
    (explicit || a.fields.get) && (Ty.storedTypes a.layouts.get [t]).toOption.any (·.any arena)
  else explicit

def loans (p : Checked) (d : Proc) : Thunk (Nat → Bool) := deferredIndex fun _ =>
  let slots := d.slots.toArray
  let shared := Arenas.ofChecked p
  fun i => match slots[i]!.ty with
    | .ref t | .slice t => shared.contains t
    | t => t.isExclusiveView

private def writableLoan (grants : Thunk (Nat → Bool)) : Op → Option Nat
  | .borrow dst src _ | .borrowCell dst src _ | .openSlice dst src .. | .compactLast dst src
  | .object (.reborrow dst src)
  | .lend dst src .. | .object (.view dst src ..) | .object (.project dst src ..)
  | .openWindow ⟨dst,src,_,_,_⟩ =>
    if grants.get dst then some src else none
  | _ => none

def writes (grants : Thunk (Nat → Bool)) : Instr → List Nat
  | .step op .. => op.foldOperands (writableLoan grants op).toList (fun changed role slot =>
      if role matches .write | .update | .take | .clear then slot :: changed else changed) (fun x _ => x)
  | _ => []

/-- Every declared read gets its own check. Forwarding to a physical
    position without that promise requires inspecting the callee. -/
def uses (ctx : Forwarding p) (grants : Thunk (Nat → Bool)) : Instr → List Nat
  | .step (.call name _ args _) .. =>
    let promised := ((ctx.find? name).map (·.decl.requiredReadOnly)).getD []
    Analysis.withMembers args.length promised fun read =>
      Analysis.Indexed.filterMap args fun j slot => if read j then none else some slot
  | ins => writes grants ins

/-- Follow whole-place actuals through physical calls, recursive groups
    and specializations. At an opaque boundary use the checked header. -/
def violation? (ctx : Forwarding p) (entry : Formal) : Option String :=
  (forwardingPlan p entry ctx).findSome? fun (name,i) => Id.run do
    let q := (ctx.find? name).get!
    let d := q.decl
    let slot := d.args[i]!
    let grants := loans p d
    if (slot.binding matches some (.edit _)) || d.takenInputs?.any (·.contains slot.name) then
      return some s!"'{slot.name}' at {d.location} requires exclusive access."
    if d.isMethod || d.nativeLeaf.isSome then
      unless d.requiredReadOnly.contains i || d.valueInputs.contains slot.name do
        return some s!"'{d.sourceName}' does not promise to preserve '{slot.name}'."
    else if let some pc := q.code.findIdx? (fun ins => (writes grants ins).contains i) then
      let line := d.body[pc]!
      return some s!"'{line.words.head!}' at {line.location} may write '{slot.name}'."
    return none

/-- Share the set of possible writes and unchecked calls across inputs. -/
def candidates (ctx : Forwarding p) (q : CheckedProc) : Thunk (Option (Std.HashSet Nat)) :=
  deferredIndex fun _ =>
    let ordinary := !q.decl.isMethod && q.decl.nativeLeaf.isNone &&
      (ctx.specializations q.decl.name).isEmpty
    if ordinary then some (Std.HashSet.ofList (q.code.toList.flatMap (uses ctx (loans p q.decl)))) else none

def review (ctx : Forwarding p) (q : CheckedProc) (i : Nat) (used := candidates ctx q) : Option String :=
  if used.get.any (fun slots => !slots.contains i) then none
  else violation? ctx (q.decl.name,i)

/-- A projected copy has no writeback. Required reads are checked together
    later. A value binding may edit its copy when its input stays intact. -/
def acceptsCopy (ctx : Forwarding p) (q : CheckedProc) (i : Nat) : Bool :=
  q.decl.requiredReadOnly.contains i ||
    (q.decl.valueInputs.contains q.decl.args[i]!.name && (review ctx q i).isNone)

@[inline] def check (ctx : Forwarding p) (q : CheckedProc) (input : Slot) (i : Nat)
    (used := candidates ctx q) : Result Unit := do
  if input.ty.owns then
    if let some cause := review ctx q i used then
      throw s!"{input.location.getD q.decl.location}: input '{input.name}' requires edit. {cause} Declare 'edit {input.name}' to update the caller's place. If the type permits copying, use 'val {input.name}' to work on a copy."

end Vive.Core.StorageInputs
