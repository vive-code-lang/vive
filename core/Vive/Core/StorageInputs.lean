-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs.Forwarding
import Vive.Core.IR.Operands
import Vive.Core.IR.StoredTypes
import Vive.Core.Requirements.Structural
import Vive.Core.IR.TypeTraversal
import Vive.Core.DeferredIndex
import Vive.Analysis.Indexed
import Vive.Analysis.Membership

namespace Vive.Core.StorageInputs
open ScalarInputs (Formal Forwarding forwardingPlan)

structure Arenas where
  fields : Thunk Bool
  stored : Ty → Bool

private def arena (t : Ty) := t matches .destinations _

private def hasNominal (t : Ty) := t.anyTerm (· matches .named ..)

private def Arenas.index (p : Checked) (cache : (f : Ty → Bool) → TypeQuery f) : Arenas :=
  let layouts := deferredIndex fun _ => Record.byName p.records
  let stored := deferredIndex fun _ => cache fun t => (Ty.storedTypes layouts.get [t]).toOption.any (·.any arena)
  ⟨deferredIndex fun _ => p.records.any fun r => r.fields.any fun f => f.ty.anyTerm arena,
    fun t => stored.get.val t⟩

/-- Instance discovery can encounter new substituted types. -/
def Arenas.ofChecked (p : Checked) : Arenas := Arenas.index p (TypeQuery.nominals p.records)

/-- During admission, the frames determine every loan target. -/
def Arenas.forLoans (p : Checked) : Arenas := Arenas.index p fun inspect =>
  let targets := p.procs.flatMap fun q => q.decl.slots.filterMap (·.ty.inner?)
  TypeQuery.memo targets id hasNominal inspect

/-- A shared reference can reserve a destination, even through a
    stored field. Phantom type arguments grant no such access. -/
def Arenas.contains (a : Arenas) (t : Ty) : Bool :=
  let explicit := t.anyTerm arena
  if hasNominal t then
    (explicit || a.fields.get) && a.stored t
  else explicit

abbrev LoanTypes := Thunk (Array Slot × Arenas)

def loans (p : Checked) (d : Proc) (shared := Arenas.forLoans p) : LoanTypes :=
  deferredIndex fun _ => (d.slots.toArray,shared)

@[inline] def withLoan? (grant : Nat → Nat → Option α) : Op → Option α
  | .borrow dst src _ | .borrowCell dst src _ | .openSlice dst src .. | .compactLast dst src
  | .object (.reborrow dst src)
  | .lend dst src .. | .object (.view dst src ..) | .object (.project dst src ..)
  | .openWindow ⟨dst,src,_,_,_⟩ => grant dst src
  | _ => none

private def writableLoan (grants : LoanTypes) := withLoan? fun dst src =>
  let (slots,shared) := grants.get
  let writable := match slots[dst]!.ty with
    | .ref t | .slice t => shared.contains t
    | t => t.isExclusiveView
  if writable then some src else none

def writes (grants : LoanTypes) : Instr → List Nat
  | .step (.call ..) .. => []
  | .step op .. => op.foldOperands (writableLoan grants op).toList (fun changed role slot =>
      if role matches .write | .update | .take | .clear then slot :: changed else changed) (fun x _ => x)
  | _ => []

/-- Every declared read gets its own check. Forwarding to a physical
    position without that promise requires inspecting the callee. -/
def uses (ctx : Forwarding p) (grants : LoanTypes) : Instr → List Nat
  | .step (.call name _ args _) .. =>
    let promised := ((ctx.find? name).map (·.decl.requiredReadOnly)).getD []
    Analysis.withMembers args.length promised fun read =>
      Analysis.Indexed.filterMap args fun j slot => if read j then none else some slot
  | ins => writes grants ins

@[inline] def exclusive (d : Proc) (s : Slot) :=
  (s.binding matches some (.edit _)) || d.takenInputs?.any (·.contains s.name)

def headerRead (d : Proc) (s : Slot) (i : Nat) :=
  d.requiredReadOnly.contains i || d.valueInputs.contains s.name ||
  match d.nativeLeaf with
  | some (.linked w) => w.ownerReads.any fun r => r.position == i && r.withoutDestinations.isEmpty
  | _ => false

/-- Follow whole-place actuals through physical calls, recursive groups
    and specializations. At an opaque boundary use the checked header. -/
def violation? (ctx : Forwarding p) (entry : Formal) (shared := Arenas.forLoans p) : Option String :=
  (forwardingPlan p entry ctx).findSome? fun (name,i) => Id.run do
    let q := (ctx.find? name).get!
    let d := q.decl
    let slot := d.args[i]!
    let grants := loans p d shared
    if exclusive d slot then
      return some s!"'{slot.name}' at {d.location} requires exclusive access."
    if d.isMethod || d.nativeLeaf.isSome then
      unless headerRead d slot i do
        return some s!"'{d.sourceName}' does not promise to preserve '{slot.name}'."
    else if let some pc := q.code.findIdx? (fun ins => (writes grants ins).contains i) then
      let line := d.body[pc]!
      return some s!"'{line.words.head!}' at {line.location} may write '{slot.name}'."
    return none

structure Candidates where
  arenas : Arenas
  slots : Thunk (Option (Std.HashSet Nat))

/-- Reuse the loan targets when a possible write needs a forwarding walk. -/
def candidates (ctx : Forwarding p) (q : CheckedProc) (shared := Arenas.forLoans p) : Candidates where
  arenas := shared
  slots := deferredIndex fun _ =>
    let ordinary := !q.decl.isMethod && q.decl.nativeLeaf.isNone &&
      (ctx.specializations q.decl.name).isEmpty
    if ordinary then some (Std.HashSet.ofList (q.code.toList.flatMap (uses ctx (loans p q.decl shared)))) else none

def review (ctx : Forwarding p) (q : CheckedProc) (i : Nat) (used := candidates ctx q) : Option String :=
  if used.slots.get.any (fun slots => !slots.contains i) then none
  else violation? ctx (q.decl.name,i) used.arenas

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
