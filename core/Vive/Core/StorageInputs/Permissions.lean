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

/-- A direct loan can already rule out an instance of a declared read.
    Share this test when many substitutions require the same worker. -/
def directReadConflicts (p : Checked) : Std.HashMap String (List Ty → Bool) :=
  let layouts := deferredIndex fun _ => Record.byName p.records
  let shared := Arenas.ofChecked p
  Std.HashMap.ofList <| p.procs.filterMap fun q =>
    if q.decl.params.isEmpty || q.decl.requiredReadOnly.isEmpty then none else
    let loans := deferredIndex fun _ => (openLoans layouts.get q).filterMap fun ((_,i),k) =>
      if i.any q.decl.requiredReadOnly.contains then some k else none
    some (q.decl.name,fun types => loans.get.any fun k => k.all (fun j => shared.contains types[j]!))

private abbrev Caller := Formal × Array (Thunk (List Parameter))

/-- Review forwarded input positions even at unreachable instructions.
    A whole instance inherits mandatory reads along executable edges. -/
def activeCalls (q : CheckedProc) : String → List Ty → Bool :=
  let live := q.bodyFlow.toOption.bind fun flow =>
    if flow.allReachable then none else some (Std.HashSet.ofList flow.calls)
  fun n ts => live.all (fun calls => calls.contains (n,ts))

@[inline] private def foldCalls (q : CheckedProc) (start : α)
    (call : α → String → List Ty → List Nat → Bool → α) :=
  let active := activeCalls q
  -- A provider inherits mandatory reads from its callback. The header
  -- supplies type arguments without a whole-input forwarding map.
  let start := q.decl.callback.elim start fun (n,ts) => call start n ts [] true
  q.code.foldl (init := start) fun out ins => match ins with
    | .step (.call n ts args _) .. => call out n ts args (active n ts)
    | _ => out

/-- Reverse the whole-input edges. Expand each written type argument
    once for all its forwarded owners, even when a recursive type grows. -/
def callers (layouts : Layouts) (p : Checked) (stop : String → Bool) : Std.HashMap Formal (List Caller) :=
  p.procs.foldl (init := {}) fun index q =>
    let d := q.decl
    let slots := d.args.toArray
    foldCalls q index fun index n ts args live =>
      if stop n then index else
      let vars := ts.toArray.map fun t => deferredIndex fun _ => exposed layouts d t
      let link := fun (out : Std.HashMap Formal (List Caller)) i j =>
        out.alter (n,j) fun rows => some (((d.name,i),vars) :: rows.getD [])
      Analysis.Indexed.foldl args (if live then link index none none else index) fun out j arg =>
        if (slots[arg]?).any (·.ty.owns) then link out (some arg) (some j) else out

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
  inputs : Array Slot
  active : Bool

private def ReviewSite.forward (s : ReviewSite) (layouts : Layouts) : ReadTrigger → List (List ReadTrigger)
  | .input i => (s.args[i]?).toList.filterMap fun j => if j < s.inputs.size then some [.input j] else none
  | .scalar i => scalarTriggers s.caller s.actuals[i]!
  | .storage i => storageTriggers layouts s.caller s.actuals[i]!

private def scopeOf (roles : List ReadTrigger) :=
  (roles.mergeSort fun x y => compare x y != .gt).eraseReps

private def ReviewSite.requests (s : ReviewSite) (layouts : Layouts) (roles : List ReadTrigger) :=
  let rows := roles.foldl (fun options role =>
    let next := s.forward layouts role
    options.flatMap fun row => next.map (· ++ row)) [[]]
  rows.map scopeOf

private def reviewSites (q : CheckedProc) :=
  let inputs := q.decl.args.toArray
  (foldCalls q [] fun out n ts args live =>
    (n,ReviewSite.mk q.decl args.toArray ts.toArray inputs live) :: out).reverse

private abbrev Scope (α : Type) := List ReadTrigger × α
abbrev ReviewPaths (α : Type) := Std.HashMap String (List (Scope α))

-- Each path names at most one input, before its type conditions.
-- Paths starting at different inputs cannot cover each other.
private def atInput (i : Nat) (row : @& Scope α) :=
  match row.1 with
  | .input j :: _ => i == j
  | _ => true

/-- Reverse the calls an input check can reach. The goal is either a
    mandatory read or a method selection in the caller's type arguments. -/
@[specialize] private def reviewPaths [BEq α] (p : Checked) (layouts : Layouts) (active : String → List α)
    (lift : String → ReviewSite → α → List α) (keep : String → α → Bool)
    (stop : String → Bool) : ReviewPaths α := Id.run do
  -- A weaker trigger covers all its extensions. Inactive recursion
  -- would otherwise enumerate combinations of irrelevant positions.
  let covers := fun (a b : Scope α) => a.2 == b.2 && a.1.all b.1.contains
  let reader : ScalarInputs.Reader p := {}
  -- Deferring just the curried lookup rebuilds the table at each position.
  let visits := deferredIndex fun _ => reader.readVisits [] {} true
  let carry := fun name (site : ReviewSite) (roles : List ReadTrigger) (prior : List (Scope α)) (targets : List α) =>
    let via := site.requests layouts roles
    targets.flatMap fun target => via.flatMap fun scope =>
      -- Reaching a private check through an inactive worker needs an
      -- incoming position. The type conditions alone may cover every position.
      if site.active || (roles matches .input _ :: _) then [(site.caller,scope,target)] else
      if prior.any (covers · (scope,target)) then [] else
      -- A general scalar proof leaves only checks of stored actuals.
      (Analysis.Indexed.filterMapArray site.args fun j i =>
        if i >= site.inputs.size then none else
        let guarded := fun (tests : List (List ReadTrigger)) => some (tests.map
          fun guards => (site.caller,ReadTrigger.input i :: scopeOf (guards ++ scope),target))
        match visits.get.check name j with
        | .never => none
        | .unlessScalar k => guarded (site.forward layouts (.storage k))
        | .always =>
          let ty := site.inputs[i]!.ty
          let permits := fun n => !visits.get.needsBody n ty j
          -- A plain owner can use the worker's grant or one shared by all its choices.
          let plain := ty.owns &&
            (permits name || (reader.context.val.methods.get.read.lookup name).any fun b =>
              let bodies := b.implementations
              !b.hasDefault && !bodies.isEmpty && bodies.all permits)
          if plain then guarded (scalarTriggers site.caller ty ++ storageTriggers layouts site.caller ty)
          else some [(site.caller,ReadTrigger.input i :: scope,target)]).flatten
  let sites := p.procs.flatMap reviewSites
  let seeds := sites.flatMap fun (n,site) => if site.active then [] else
    carry n site [] [] ((active n).flatMap (lift n site))
  if seeds.isEmpty then return {}
  let calls := sites.foldl (init := ({} : Std.HashMap String (List ReviewSite))) fun acc (n,site) =>
    if stop n then acc else acc.alter n fun entries => some (site :: entries.getD [])
  let visit : Analysis.Worklist.Visitor (Proc × Scope α) (ReviewPaths α) := fun (d,row) rest seen => do
    let n := d.name
    let (roles,k) := row
    let prior := seen.getD n []
    let peers := match roles with
      | .input i :: _ => prior.filter (atInput i)
      | _ => prior
    if peers.any (covers · row) || !keep n k then return (rest,seen)
    -- Record a declared read's triggers together before following a
    -- recursive call that can permute the type arguments.
    let mut declared := []
    if let .input i :: guards := roles then
      if d.requiredReadOnly.contains i then
        let t := d.args[i]!.ty
        let triggers := scalarTriggers d t ++ storageTriggers layouts d t
        declared := triggers.map fun origin => (scopeOf (origin ++ guards),k)
    let mut rows := prior
    let mut fresh := []
    for item in declared ++ [row] do
      -- Without extra triggers the row already passed the coverage test.
      if !declared.isEmpty && rows.any (covers · item) then continue
      let candidates := if declared.isEmpty then peers else rows
      if candidates.any (covers item) then rows := rows.filter fun old => !covers item old
      rows := item :: rows
      fresh := item.1 :: fresh
    let seen := seen.insert n rows
    let mut out := rest
    for site in calls.getD n [] do
      let prior := seen.getD site.caller.name []
      let targets := lift n site k
      out := fresh.flatMap (fun scope => carry n site scope prior targets) ++ out
    return (out,seen)
  return (Analysis.Worklist.run seeds {} visit).toOption.getD {}

/-- A scalar argument satisfies its own storage condition. -/
def duties (rows : List (Scope Parameter)) : List ConditionalRead :=
  rows.filterMap fun (scope,k) =>
    if k.any (fun i => scope.contains (.scalar i)) then none else some ⟨scope,k⟩

/-- Parameter indices keep the reverse walk finite. -/
def reviewLoans (p : Checked) (active : Thunk Loans) (stop : String → Bool := fun _ => false) : Reviews := Id.run do
  let facts := active.get
  if facts.isEmpty || p.procs.all (fun q => q.allReachable.toOption.getD true) then return {}
  let layouts := Record.byName p.records
  let goals := fun n => facts.getD (n,none) []
  let lift := fun (_ : String) (s : ReviewSite) (k : Parameter) =>
    k.elim [none] fun i => exposed layouts s.caller s.actuals[i]!
  let seed := fun n => if stop n then [] else goals n
  let paths := reviewPaths p layouts seed lift (fun n k => !(goals n).contains k) stop
  return paths.map fun _ rows => duties rows

abbrev Selection := ProcInstance × Option Nat

/-- Only propagate method tuples already present in the finite selection
    graph. A method's own default retains its nested calls. -/
def reviewMethods (p : Checked) (workers : Std.HashMap String CheckedProc) (active : String → List Selection)
    (keep : String → Selection → Bool) (stop : String → Bool) : ReviewPaths Selection :=
  let lift := fun n (s : ReviewSite) (goal : Selection) =>
    [(goal.1.subst (workers[n]!.decl.params.zip s.actuals.toList),goal.2)]
  reviewPaths p (Record.byName p.records) active lift keep stop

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

def bodyUses (p : Checked) (q : CheckedProc) (arenas : Arenas) : FormalPlan.Uses ProcInstance :=
  let d := q.decl
  let grants := loans p d arenas
  let inputs : FormalPlan.Uses ProcInstance := d.args.toArray.mapIdx fun i s =>
    if exclusive d s || (d.nativeLeaf.isSome && !headerRead d s i)
    then none else some []
  q.code.foldl (fun rows ins => match ins with
    | .step (.call ..) .. =>
      FormalPlan.clearWritten (ScalarInputs.retain d ProcInstance.mk rows ins) (writes grants ins)
    | _ => FormalPlan.clearWritten rows (writes grants ins)) inputs

end Vive.Core.StorageInputs
