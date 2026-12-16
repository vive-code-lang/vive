-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs.Uses
import Vive.Core.IR.Operands
import Vive.Core.IR.StoredTypes
import Vive.Core.Check.PlaceKeys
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

abbrev Targets := Thunk (Array Slot × Arenas)

@[inline] def withLoan? (grant : Nat → Nat → Option α) : Op → Option α
  | .borrow dst src _ | .borrowCell dst src _ | .openSlice dst src .. | .compactLast dst src
  | .object (.reborrow dst src)
  | .lend dst src .. | .object (.view dst src ..) | .object (.project dst src ..)
  | .openWindow ⟨dst,src,_,_,_⟩ => grant dst src
  | _ => none

private def writableLoan (grants : Targets) := withLoan? fun dst src =>
  let (slots,shared) := grants.get
  let writable := match slots[dst]!.ty with
    | .ref t | .slice t => shared.contains t
    | t => t.isExclusiveView
  if writable then some src else none

def directWrites (g : Targets) (op : Op) :=
  op.foldOperands (writableLoan g op).toList (fun changed role slot =>
    if role matches .write | .update | .take | .clear then slot :: changed else changed) (fun x _ => x)

@[inline] def exclusive (d : Proc) (s : Slot) :=
  (s.binding matches some (.edit _)) || d.takenInputs?.any (·.contains s.name)

/-- Forwarding a stored loan also forwards its auxiliary bank. Review
    both effects, including overrides and calls through unmarked inputs. -/
private def retainedMember (ctx : Forwarding p) (shared : Arenas) (name : String) (i : Nat) := Id.run do
  let some q := ctx.find? name | return false
  if ScalarInputs.scalarType q.decl q.decl.args[i]!.ty then return ScalarInputs.preserves p q i ctx
  return (forwardingPlan p (name,i) ctx).all fun (n,j) =>
    (ctx.find? n).any fun worker =>
      let d := worker.decl
      let s := d.args[j]!
      let targets := deferredIndex fun _ => (d.slots.toArray,shared)
      let read := s.ty.isLoan || (s.ty.owns && (d.requiredReadOnly.contains j || d.valueInputs.contains s.name))
      s.live && read && !s.ty.isExclusiveView && !exclusive d s &&
        !d.isMethod && d.nativeLeaf.isNone && worker.code.all fun
        | .step (.call ..) .. => true
        | .step (.bank bank) .. => ScalarInputs.bankKeeps d bank j
        | .step op .. => !(directWrites targets op).contains j
        | _ => true

structure Scoped where
  owners : Array (Option Nat)
  retains : String → Nat → Bool

/-- Retain the original slot of a stored loan and of each sibling
    exposed with it. Parent slots precede their children. -/
def Scoped.member? (s : Scoped) (i : Nat) : Option Nat := do
  let owner ← s.owners[i]!
  guard (owner != i)
  return owner

def Scoped.forwarded (s : Scoped) (name : String) (args : List Nat) :=
  Analysis.Indexed.filterMap args fun pos i => do
    let owner ← s.member? i
    guard (!s.retains name pos)
    return owner

def Scoped.partition (s : Scoped) (g : Targets) : Op → Bool
  | .pack r ids | .unpack r ids =>
    s.owners[r]!.isSome && Check.partition (g.get.1[·]!) r ids
  | _ => false

structure LoanTypes where
  targets : Targets
  members : Option Scoped

abbrev LoanTypes.get (g : LoanTypes) := g.targets.get

def loans (p : Checked) (d : Proc) (shared := Arenas.forLoans p) : LoanTypes :=
  let targets := deferredIndex fun _ => (d.slots.toArray,shared)
  let members : Option Scoped := if !d.args.any (fun s => s.origins.isSome && s.ty.owns) then none else
    let slots := targets.get.1
    let owners := Slot.indexHomes slots
      (fun i => if slots[i]!.origins.isSome && slots[i]!.ty.owns then some i else none)
      (fun xs parent _ => xs[parent]!)
    some ⟨owners,retainedMember (.indexed p) shared⟩
  ⟨targets,members⟩

def writes (grants : LoanTypes) : Instr → List Nat
  | .step (.call name _ args _) .. => grants.members.elim [] (·.forwarded name args)
  | .step op .. =>
    let direct := directWrites grants.targets op
    match grants.members with
    | none => direct
    | some s =>
      if s.partition grants.targets op then [] else
      let effects := match op with
        | .bank (.save k _) | .bank (.restore _ k) => k :: direct
        | _ => direct
      direct ++ effects.filterMap s.member?
  | _ => []

/-- Every declared read gets its own check. Forwarding to a physical
    position without that promise requires inspecting the callee. -/
def uses (ctx : Forwarding p) (grants : LoanTypes) : Instr → List Nat
  | .step (.call name _ args _) .. =>
    let promised := ((ctx.find? name).map (·.decl.requiredReadOnly)).getD []
    let possible := Analysis.withMembers args.length promised fun read =>
      Analysis.Indexed.filterMap args fun j slot => if read j then none else some slot
    grants.members.elim possible fun s => s.forwarded name args ++ possible
  | ins => writes grants ins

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

def changes (p : Checked) (q : CheckedProc) (arena : Arenas) :=
  Std.HashSet.ofList (q.code.toList.flatMap (writes (loans p q.decl arena)))

/-- Check every slot in one pass over the worker's writes. -/
def checkedSlots (p : Checked) (q : CheckedProc) (arena : Arenas) : Array Bool :=
  let d := q.decl
  let changed := changes p q arena
  d.args.toArray.mapIdx fun i s => !exclusive d s &&
    if d.isMethod || d.nativeLeaf.isSome then headerRead d s i else !changed.contains i

abbrev Checks := Std.HashMap String (Thunk (Array Bool))
def checked (p : Checked) (shared : Arenas) : Checks :=
  p.indexByName fun q => deferredIndex fun _ => checkedSlots p q shared

def permits (rows : Checks) (key : ScalarInputs.Formal) :=
  (rows[key.1]?).any fun slots => slots.get[key.2]? == some true

/-- Share forwarding positions and writes across declared owner reads.
    Short lists cost less to walk directly. Refusals keep their first cause. -/
@[inline] def checkBatch {p : Checked} (ctx : Forwarding p) (calls : Thunk ScalarInputs.Forwarded.Index)
    (rows : Thunk Checks) (q : CheckedProc) (input : Slot) (i : Nat) (used : Candidates) : Result Unit :=
  if input.ty.owns && (q.decl.requiredReadOnly matches _ :: _ :: _ :: _) &&
     (used.slots.get.any (fun slots => !slots.contains i) ||
      (calls.get.plan ctx (q.decl.name,i)).all (permits rows.get))
  then .ok () else check ctx q input i used

end Vive.Core.StorageInputs
