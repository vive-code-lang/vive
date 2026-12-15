-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation
import Vive.Analysis.Worklist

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

/-- Review forwarded input positions even at unreachable instructions.
    A whole instance inherits mandatory reads along executable edges. -/
def activeCalls (q : CheckedProc) : String → List Ty → Bool :=
  let live := q.bodyFlow.toOption.bind fun flow =>
    if flow.allReachable then none else some (Std.HashSet.ofList flow.calls)
  fun n ts => live.all (fun calls => calls.contains (n,ts))

/-- Reverse the whole-input edges. Expand each written type argument
    once for all its forwarded owners, even when a recursive type grows. -/
def callers (layouts : Layouts) (p : Checked) (stop : String → Bool) : Std.HashMap Formal (List Caller) :=
  p.procs.foldl (init := {}) fun index q =>
    let d := q.decl
    let slots := d.args.toArray
    let active := activeCalls q
    let call := fun (use_ : Bool) (index : Std.HashMap Formal (List Caller)) n (ts : List Ty) args =>
      if stop n then index else
      let vars := ts.toArray.map fun t => deferredIndex fun _ => exposed layouts d t
      let link := fun (out : Std.HashMap Formal (List Caller)) i j =>
        out.alter (n,j) fun rows => some (((d.name,i),vars) :: rows.getD [])
      Analysis.Indexed.foldl args (if use_ then link index none none else index) fun out j arg =>
        if (slots[arg]?).any (·.ty.owns) then link out (some arg) (some j) else out
    -- A provider inherits mandatory reads from its callback. The header
    -- supplies type arguments without a whole-input forwarding map.
    let index := d.callback.elim index fun (n,ts) => call true index n ts []
    q.code.foldl (init := index) fun index ins => match ins with
      | .step (.call n ts args _) .. => call (active n ts) index n ts args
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

abbrev Reviews := Std.HashMap String (List ConditionalRead)

private def scalarTriggers (d : Proc) (t : Ty) : List (List ReadTrigger) :=
  if ScalarInputs.scalarType d t then [[]] else
  match t with
  | .var n => [[.scalar (d.params.idxOf n)]]
  | _ => []

private def storageTriggers (layouts : Layouts) (d : Proc) (t : Ty) :=
  (exposed layouts d t).map fun k => k.toList.map ReadTrigger.storage

private structure ReviewSite where
  caller : Proc
  args : Array Nat
  actuals : Array Ty
  width : Nat
  active : Bool

private def ReviewSite.inputs (s : ReviewSite) :=
  s.args.toList.filterMap fun j => if j < s.width then some [ReadTrigger.input j] else none

private def ReviewSite.forward (s : ReviewSite) (layouts : Layouts) : ReadTrigger → List (List ReadTrigger)
  | .input i => (s.args[i]?).toList.filterMap fun j => if j < s.width then some [.input j] else none
  | .scalar i => scalarTriggers s.caller s.actuals[i]!
  | .storage i => storageTriggers layouts s.caller s.actuals[i]!

private def combine (a b : List ReadTrigger) :=
  ((a ++ b).mergeSort fun x y => compare x y != .gt).eraseDups

private def ReviewSite.apply (s : ReviewSite) (layouts : Layouts) (k : Parameter) (roles : List ReadTrigger) :
    List (String × ConditionalRead) :=
  -- Reaching a private check through an inactive worker needs an
  -- incoming position. A forwarded input already names that position.
  let start := if s.active || (roles matches .input _ :: _) then [[]] else s.inputs
  let via := roles.foldl (fun options role =>
    let next := s.forward layouts role
    options.flatMap fun row => next.map (combine row)) start
  let targets := k.elim [none] fun i => exposed layouts s.caller s.actuals[i]!
  targets.flatMap fun j => via.map fun row => (s.caller.name,⟨row,j⟩)

private def reviewSites (q : CheckedProc) (stop : String → Bool) :=
  let d := q.decl
  let active := activeCalls q
  let width := d.args.length
  let site := fun (n : String) (ts : List Ty) (args : List Nat) (live : Bool) =>
    if stop n then none else some (n,ReviewSite.mk d args.toArray ts.toArray width live)
  let driver := d.callback.bind fun (n,ts) => site n ts [] true
  driver.toList ++ q.code.toList.filterMap fun
    | .step (.call n ts args _) .. => site n ts args (active n ts)
    | _ => none

/-- Follow positional reviews separately from executable instance requests.
    Parameter indices keep the reverse walk finite, even at recursive sites. -/
def reviewLoans (p : Checked) (active : Thunk Loans) (stop : String → Bool := fun _ => false) : Reviews := Id.run do
  if p.procs.all (fun q => q.allReachable.toOption.getD true) then return {}
  let facts := active.get
  if facts.isEmpty then return {}
  let layouts := Record.byName p.records
  let sites := p.procs.flatMap (reviewSites · stop)
  let seeds := sites.flatMap fun (n,site) => if site.active then [] else
    (facts.getD (n,none) []).flatMap fun k => site.apply layouts k []
  if seeds.isEmpty then return {}
  let calls := sites.foldl (init := ({} : Std.HashMap String (List ReviewSite))) fun acc (n,site) =>
    acc.alter n fun entries => some (site :: entries.getD [])
  let workers := p.proceduresByName
  -- A weaker trigger covers all its extensions. Inactive recursion
  -- would otherwise enumerate combinations of irrelevant positions.
  let covers := fun (a b : ConditionalRead) =>
    a.withoutDestinations == b.withoutDestinations && a.ifChecked.all b.ifChecked.contains
  let visit : Analysis.Worklist.Visitor (String × ConditionalRead) Reviews := fun (n,row) rest seen => do
    let k := row.withoutDestinations
    let prior := seen.getD n []
    if (facts.getD (n,none) []).contains k || prior.any (covers · row) then return (rest,seen)
    let seen := seen.insert n (row :: prior.filter fun old => !covers row old)
    let mut out := rest
    if let .input i :: guards := row.ifChecked then
      let d := workers[n]!.decl
      if d.requiredReadOnly.contains i then
        let t := d.args[i]!.ty
        let triggers := scalarTriggers d t ++ storageTriggers layouts d t
        out := triggers.map (fun origin => (n,ConditionalRead.mk (combine guards origin) k)) ++ out
    for site in calls.getD n [] do
      out := site.apply layouts k row.ifChecked ++ out
    return (out,seen)
  return (Analysis.Worklist.run seeds {} visit).toOption.getD {}

def ownedInput (d : Proc) (s : Slot) :=
  s.live && s.ty.owns && !ScalarInputs.scalarType d s.ty

def eligible (d : Proc) (s : Slot) :=
  ownedInput d s && !exclusive d s

structure Reader (p : Checked) where
  forwarding : ScalarInputs.Reader p := {}
  arenas : Arenas := .forLoans p
  checks : Thunk Checks := deferredIndex fun _ => checked p arenas
  loans : Thunk Loans := deferredIndex fun _ => parameterLoans p
  reviews : Thunk Reviews := deferredIndex fun _ => reviewLoans p loans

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
