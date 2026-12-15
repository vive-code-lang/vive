-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation

namespace Vive.Core.StorageInputs

/-- No position means the worker requires the read, even when its own
    caller could supply mutable storage. -/
private abbrev Formal := String × Option Nat
/-- With no free parameter the destination is already in storage. -/
private abbrev Parameter := Option Nat
private abbrev Access := Formal × Parameter
abbrev Loans := Std.HashMap Formal (List Parameter)
private abbrev Layouts := Std.HashMap String Record

/-- A destination is writable now. A stored parameter can introduce
    one after substitution. Phantom arguments have no storage. -/
def exposed (layouts : Layouts) (d : Proc) (ty : Ty) : List Parameter :=
  let stored := (Ty.storedTypes layouts [ty]).toOption.getD []
  if stored.any (· matches .destinations _) then [none]
  else stored.filterMap fun
    | .var n => if ScalarInputs.scalarType d (.var n) then none else some (d.params.idxOf? n)
    | _ => none

def openLoans (layouts : Layouts) (q : CheckedProc) : List Access :=
  let d := q.decl
  if d.params.isEmpty then [] else
  let slots := deferredIndex fun _ => d.slots.toArray
  let vars := deferredIndex fun _ =>
    TypeQuery.memo (d.slots.filterMap (·.ty.inner?)) id (fun _ => true) (exposed layouts d)
  let width := d.args.length
  let grant := fun (dst src : Nat) => do
    guard (src < width && slots.get[src]!.ty.owns)
    match slots.get[dst]!.ty with
    | .ref t | .slice t =>
      guard (!TypeGrowth.isGround t)
      return (vars.get.val t).map fun param => ((d.name,some src),param)
    | _ => none
  q.code.toList.flatMap fun
    | .step op .. => (withLoan? grant op).getD []
    | _ => []

private abbrev Caller := Formal × Array (Thunk (List Parameter))

/-- Reverse the whole-input edges. Expand each written type argument
    once for all its forwarded owners, even when a recursive type grows. -/
def callers (layouts : Layouts) (p : Checked) (stop : String → Bool) : Std.HashMap Formal (List Caller) :=
  p.procs.foldl (init := {}) fun index q =>
    let d := q.decl
    let slots := d.args.toArray
    let call := fun (index : Std.HashMap Formal (List Caller)) n (ts : List Ty) args =>
      if stop n then index else
      let vars := ts.toArray.map fun t => deferredIndex fun _ => exposed layouts d t
      let link := fun (out : Std.HashMap Formal (List Caller)) i j =>
        out.alter (n,j) fun rows => some (((d.name,i),vars) :: rows.getD [])
      Analysis.Indexed.foldl args (link index none none) fun out j arg =>
        if (slots[arg]?).any (·.ty.owns) then link out (some arg) (some j) else out
    -- A provider inherits mandatory reads from its callback. The header
    -- supplies type arguments without a whole-input forwarding map.
    let index := d.callback.elim index fun (n,ts) => call index n ts []
    q.code.foldl (init := index) fun index ins => match ins with
      | .step (.call n ts args _) .. => call index n ts args
      | _ => index

def parameterLoans (p : Checked) (stop : String → Bool := fun _ => false) : Loans := Id.run do
  unless p.arenaReads?.isSome do return {}
  let layouts := Record.byName p.records
  let roots := p.procs.flatMap (openLoans layouts)
  if roots.isEmpty then return {}
  let edges := callers layouts p stop
  let required := Std.HashSet.ofList <| p.procs.flatMap fun q =>
    q.decl.requiredReadOnly.map fun i => (q.decl.name,some i)
  let transfer := fun (key,param) =>
    let via := (edges.getD key []).flatMap fun (caller,vars) =>
      (param.elim [none] fun j => (vars[j]?.map Thunk.get).get!).map (caller,·)
    if required.contains key then ((key.1,none),param) :: via else via
  let seen := (Analysis.Reachable.reachableFromRoots roots (fun k => .ok (transfer k))).toOption.getD []
  return seen.foldl (fun facts (key,param) =>
    facts.alter key fun vars => some (param :: vars.getD [])) {}

def requirements (q : CheckedProc) (conditions : Thunk Loans) : List (Option Nat) :=
  if q.decl.params.isEmpty then [] else conditions.get.getD (q.decl.name,none) []

def ownedInput (d : Proc) (s : Slot) :=
  s.live && s.ty.owns && !ScalarInputs.scalarType d s.ty

def eligible (d : Proc) (s : Slot) :=
  ownedInput d s && !exclusive d s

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

structure Reader (p : Checked) where
  forwarding : ScalarInputs.Reader p := {}
  arenas : Arenas := .forLoans p
  checks : Thunk Checks := deferredIndex fun _ => checked p arenas
  loans : Thunk Loans := deferredIndex fun _ => parameterLoans p

/-- Without calls, the ordinary candidate set contains only writes.
    With several forwarding queries, share the call index and write sets. -/
def Reader.preserves (r : Reader p) (q : CheckedProc) (used : Candidates) (width : Thunk Nat) (i : Nat) :=
  let ctx := r.forwarding.context.val
  let key := (q.decl.name,i)
  if used.slots.get.any (fun slots => !slots.contains i) then true
  else match width.get with
    | 0 => false
    | 1 => (violation? ctx key used.arenas).isNone
    | _ => (r.forwarding.cache.val.get.plan ctx key).all (permits r.checks.get)

def permission? (conditions : Loans) (name : String) (slot input : Nat) : Option OwnerRead := do
  let deps := conditions.getD (name,some slot) []
  guard (!deps.contains none)
  return ⟨input,(deps.filterMap id).mergeSort⟩

/-- An inferred permission leaves the authored mode and the scalar
    sharing rule intact. A concrete destination loan prevents the grant. -/
def permissions (r : Reader p) (q : CheckedProc) : List OwnerRead :=
  let d := q.decl
  let used := candidates r.forwarding.context.val q r.arenas
  let width := deferredIndex fun _ =>
    if used.slots.get.isSome && !q.code.any (· matches .step (.call ..) ..) then 0
    else d.args.countP (eligible d)
  Analysis.Indexed.filterMap d.args fun i s => do
    guard (eligible d s)
    guard (r.preserves q used width i)
    permission? r.loans.get d.name i i

def bodyUses (p : Checked) (q : CheckedProc) (arenas : Arenas) : ScalarInputs.Retained ProcInstance :=
  let d := q.decl
  let grants := loans p d arenas
  let inputs : ScalarInputs.Retained ProcInstance := d.args.toArray.mapIdx fun i s =>
    if exclusive d s || (d.nativeLeaf.isSome && !headerRead d s i)
    then none else some []
  q.code.foldl (fun rows ins => match ins with
    | .step (.call ..) .. => ScalarInputs.retain d ProcInstance.mk rows ins
    | _ => ScalarInputs.clearWritten rows (writes grants ins)) inputs

end Vive.Core.StorageInputs
