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
private def exposed (layouts : Layouts) (d : Proc) (ty : Ty) : List Parameter :=
  let stored := (Ty.storedTypes layouts [ty]).toOption.getD []
  if stored.any (· matches .destinations _) then [none]
  else stored.filterMap fun
    | .var n => if ScalarInputs.scalarType d (.var n) then none else some (d.params.idxOf? n)
    | _ => none

private def openLoans (layouts : Layouts) (q : CheckedProc) : List Access :=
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
private def callers (layouts : Layouts) (p : Checked) : Std.HashMap Formal (List Caller) := Id.run do
  let mut index := {}
  for q in p.procs do
    let d := q.decl
    let slots := d.args.toArray
    for ins in q.code do
      let .step (.call n ts args _) .. := ins | continue
      let vars := ts.toArray.map fun t => deferredIndex fun _ => exposed layouts d t
      let call := ((d.name,none),vars)
      index := index.alter (n,none) fun rows => some (call :: rows.getD [])
      for (arg,j) in args.zipIdx do
        unless (slots[arg]?).any (·.ty.owns) do continue
        let row := ((d.name,some arg),vars)
        index := index.alter (n,some j) fun rows => some (row :: rows.getD [])
  return index

def parameterLoans (p : Checked) : Loans := Id.run do
  unless p.arenaReads?.isSome do return {}
  let layouts := Record.byName p.records
  let roots := p.procs.flatMap (openLoans layouts)
  if roots.isEmpty then return {}
  let edges := callers layouts p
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

def eligible (d : Proc) (s : Slot) :=
  s.live && s.ty.owns && !exclusive d s && !ScalarInputs.scalarType d s.ty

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
    let deps := r.loans.get.getD (d.name,some i) []
    guard (!deps.contains none)
    return ⟨i,(deps.filterMap id).mergeSort⟩

end Vive.Core.StorageInputs
