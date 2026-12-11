-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Analysis.Flow.Solver
import Vive.Core.Optimize.Borrows.Projection
import Vive.Core.Optimize.CallIndex
import Vive.Core.Optimize.Loops.Info

namespace Vive.Core.Borrows

private abbrev Facts := List (Nat × Location)

private def meet (a b : Facts) : Facts := a.filter fun (i,loc) => b.lookup i == some loc

/-- A bank cleanup also invalidates places outside the explicit operands. -/
private def writes? (kept : InputPlan) : Op → Option (List Nat)
  | .bank .cleanup => none
  | .call name _ args _ => some (kept.writes name args)
  | op => some <| op.foldOperands [] (fun xs role i => match role with
    | .write | .update | .take | .clear => i :: xs
    | _ => xs) (fun xs _ => xs)

private inductive Transfer where
  | forget (writes : List Nat)
  | borrow (dst : Nat) (loc : Location)
  | clear
  deriving Inhabited

private def Transfer.ofWrites (tracked : Array Bool) : Option (List Nat) → Transfer
  | none => .clear
  | some ids => .forget (ids.filter (tracked[·]!))

private def transfer (kept : InputPlan) (tracked : Array Bool) : Instr → Transfer
  | .step (.borrow dst src path) .. => .borrow dst ⟨src,path⟩
  | .step op .. => Transfer.ofWrites tracked (writes? kept op)
  | _ => .forget []

private def retained (writes : List Nat) (facts : Facts) :=
  facts.filter fun (i,loc) => !writes.contains i && !writes.contains loc.base

/-- A single write compares homes directly. Index wide calls and releases. -/
private def indexed (writes : List Nat) (facts : Facts) : Facts := match writes with
  | [] => facts
  | [slot] => facts.filter fun (i,loc) => i != slot && loc.base != slot
  | _ =>
    if (writes.drop 3).isEmpty || (facts.drop 3).isEmpty then retained writes facts else
      let slots := Std.HashSet.ofList writes
      facts.filter fun (i,loc) => !slots.contains i && !slots.contains loc.base

@[csimp] private theorem retained_eq : retained = indexed := by
  funext writes facts
  unfold indexed
  split
  · simp [retained]
  · unfold retained
    congr 1
    funext ⟨i,loc⟩
    apply Bool.eq_iff_iff.mpr
    simp
  · split
    · rfl
    · simp only [retained, Std.HashSet.contains_ofList]

private def Transfer.apply (t : Transfer) (facts : Facts) : Facts :=
  match t with
  | .clear => []
  | .forget writes => retained writes facts
  | .borrow dst loc =>
    let parent := if loc.path.indirect then facts.lookup loc.base else none
    let loc := parent.elim loc (·.extend loc.path.fieldsRev)
    (dst,loc) :: retained [dst] facts

/-- An ordinary call can replace actuals on either exit. A failed
    window preflight made no call. -/
private def Transfer.send (t : Transfer) (before : Facts) (call : Bool)
    (edges : List (Nat × SSA.Exit)) : List (Nat × Facts) :=
  let after := t.apply before
  edges.map fun (dst,exit) => (dst, if exit == .success || (call && exit == .refusal) then after else before)

private def origins (p : CheckedProc) (kept : InputPlan) : Option (Array (Option Facts)) := do
  guard <| p.code.any fun i => i matches .step (.borrow ..) ..
  -- Every place fact names a loan and a base from a borrow. Ordinary
  -- scalar assignments to unrelated slots preserve all such facts.
  let tracked := p.code.foldl (init := Array.replicate p.graph.fixedInputs.size false) fun slots ins =>
    match ins with
    | .step (.borrow dst src _) .. => (slots.set! dst true).set! src true
    | _ => slots
  let transfers := p.code.map (transfer kept tracked)
  Vive.Analysis.forward p.code.size [] meet fun pc before =>
    let ins := p.code[pc]!
    transfers[pc]!.send before (ins matches .step (.call ..) ..) (SSA.successors ins)

private def whole (facts : Facts) (loan : Nat) : Option Nat := do
  let loc ← facts.lookup loan
  guard (!loc.path.indirect && loc.path.fieldsRev.isEmpty)
  return loc.base

private def observation (slots : Array Slot) (facts : Facts) : Op → Option Op
  | .borrow dst loan ⟨true,fields⟩ => do
    let origin ← facts.lookup loan
    return .borrow dst origin.base (origin.path.extend fields)
  | .scalar dst (.project loan ⟨true,fields⟩) => do
    let origin ← facts.lookup loan
    return Op.readPlace dst origin.base slots[dst]!.ty (origin.path.extend fields)
  | op => observeStorage (whole facts) op

private abbrev Uses := Std.HashSet SSA.Value

private structure Demand where
  values : Uses := {}
  homes : Std.HashSet Nat := {}

/-- Most uses already have a name in the checked graph. A projected read can
    introduce a base that the old instruction did not read. In that case
    retain definitions of that reference home until the graph is rebuilt. -/
private def Demand.read (d : Demand) (p : CheckedProc) (pc i : Nat) (required := true) : Demand :=
  match p.graph.valueAt? pc i with
  | some v => {d with values := d.values.insert v}
  | none => if required then {d with homes := d.homes.insert i} else d

/-- Reference definitions keep their PCs under projection. Compute liveness
    on the rewritten uses before rebuilding SSA. A fallible cell lookup
    retains its original access and refusal even when its result is unused. -/
private def liveAddresses (p : CheckedProc) (body : Array Instr) (refs : Array Bool) : Uses := Id.run do
  let mut demand : Demand := {}
  let mut parents : Std.HashMap SSA.Value (List SSA.Value) := {}
  for param in p.graph.parameters do
    if param.value.home?.any (fun i => refs[i]!) then
      parents := parents.insert param.value param.inputs
  for h : pc in [:body.size] do
    match body[pc] with
    | .step (.borrow dst src _) .. =>
      if refs[src]! then
        if let some v := p.graph.valueAt? pc src then parents := parents.insert (.result pc dst true) [v]
        else demand := {demand with homes := demand.homes.insert src}
    | .step (.drop _) .. => pure ()
    | .step op .. =>
      demand := op.foldOperands demand (fun d role i =>
        if refs[i]! && role != .write && role != .clear then d.read p pc i (role != .actual) else d)
        (fun d _ => d)
    | .ret _ =>
      for use in p.graph.sites[pc]!.returns do
        if refs[use.home]! then demand := {demand with values := demand.values.insert use.value}
    | _ => pure ()
  let mut live := demand.values
  unless demand.homes.isEmpty do
    for h : pc in [:body.size] do
      if let .step (.borrow dst ..) .. := body[pc] then
        if demand.homes.contains dst then live := live.insert (.result pc dst true)
  let mut todo := live.toList
  while !todo.isEmpty do
    let v :: rest := todo | break
    todo := rest
    for parent in parents.getD v [] do
      unless live.contains parent do
        live := live.insert parent
        todo := parent :: todo
  return live

/-- Restrict the call to scalars and shared reference inputs so that
    no reference can leave it. -/
private def sharedSummary? (p : CheckedProc) (slots : Array Slot) (summary : String → CallSummary)
    (name : String) (args : List Nat) : Option CallSummary := do
  let formals ← p.graph.calls[name]?
  for i in args, f in formals do
    guard (f.sharedReference || slots[i]!.ty.isScalar)
  return summary name

private structure UseAtCall where
  first : Nat
  pc : Nat
  formal : Nat
  effects : Thunk (Option CallSummary)

private def UseAtCall.permits (use : UseAtCall) (immutable : Bool) : Bool :=
  use.effects.get.any fun s =>
    (immutable && s.readOnly) || (s.readOnlyForShared && s.indexedReads?.any (·.contains use.formal))

/-- Redirect a private snapshot to its source place when every observer sees
    the value at the original read. A shared incoming reference is immutable
    throughout the procedure. Other sources are stable through a straight-line
    run preparing a single call with fresh local copies and loans. -/
private def borrowedSnapshots (p : CheckedProc) (slots : Array Slot)
    (summary : String → CallSummary) : Std.HashMap Nat Location := Id.run do
  let shared := p.decl.args.any Slot.sharedReferenceInput
  let n := p.decl.args.length
  let localSlot := fun i => i ≥ n && slots[i]!.placeHome.isNone
  let mut loans := #[]
  let aggregate := fun i => slots[i]!.ty matches .named .. | .array ..
  for h : pc in [:p.code.size] do
    if let .step (.borrow dst src path) .. := p.code[pc] then
      if !path.indirect && localSlot dst && localSlot src && !slots[src]!.ty.isLoan &&
          (shared || aggregate src) then
        loans := loans.push (src,dst,pc)
  if loans.isEmpty then return {}
  let mut uses := Array.replicate slots.size 0
  let mut sources : Std.HashMap Nat (Nat × Location) := {}
  let mut calls := Array.replicate slots.size ([] : List UseAtCall)
  let mut start := 0
  for s in slots do
    if let some (parent,_) := s.placeHome then uses := uses.modify parent (· + 1)
  for h : pc in [:p.code.size] do
    let .step op .. := p.code[pc] | continue
    if let .call name _ args [] := op then
      -- An actual bound to a field can overwrite its enclosing value.
      let first := if args.any (fun i => slots[i]!.placeHome.isSome) then pc else max start p.graph.heads[pc]!
      -- Demand the callee's effects only for otherwise eligible snapshots.
      let effects := Thunk.mk fun _ => sharedSummary? p slots summary name args
      for i in args, formal in [:args.length] do
        if slots[i]!.ty.isLoan then
          calls := calls.modify i (⟨first,pc,formal,effects⟩ :: ·)
        else
          uses := uses.modify i (· + 1)
      start := pc + 1
      continue
    let mut dst? := none
    match op with
    | .scalar dst (.project src path) =>
      sources := sources.insert dst (pc,⟨src,path⟩)
      dst? := some dst
    | .scalar dst (.copy src) =>
      sources := sources.insert dst (pc,⟨src,{}⟩)
      dst? := some dst
    | .borrow dst .. => dst? := some dst
    | _ => pure ()
    unless dst?.any (fun i => localSlot i && !p.occupiedAt pc i) do
      start := pc + 1
    if op matches .endLoans .. then continue
    if let .drop i := op then
      if slots[i]!.ty.isLoan then continue
    uses := op.foldOperands uses (fun counts _ i => counts.modify i (· + 1))
      (fun counts arg => match arg with | .reg i => counts.modify i (· + 1) | .lit .. => counts)
  let mut found := {}
  for (src,dst,atLoan) in loans do
    -- The only two uses of the snapshot are its definition and this borrow.
    -- The only use of the reference outside an observer or a loan end is its definition.
    if uses[src]! == 2 && uses[dst]! == 1 then
      let some (atCopy,origin) := sources[src]? | continue
      let immutable := origin.path.indirect && origin.base < n && slots[origin.base]!.sharedReferenceInput
      unless immutable do
        let [use] := calls[dst]! | continue
        unless aggregate src && use.first ≤ atCopy && atCopy < atLoan && atLoan < use.pc do continue
      if calls[dst]!.all (·.permits immutable) then
        found := found.insert src origin
  return found

/-- A single producer of a vacant local supplies its value wherever the
    checker finds the slot occupied. Find loads of the same field inside a
    loop that has already observed it before entry. -/
private def capturedFields (p : CheckedProc) (kept : InputPlan) (stable : Nat → Bool) :
    Array (Nat × Nat) := Id.run do
  let slots := p.decl.indexedSlots
  let args := p.decl.args.length
  let info := Thunk.mk fun _ => Loops.discover p
  -- Charge the added scalar live ranges to the original instruction and slot counts.
  let mut budget := p.code.size + p.graph.fixedInputs.size
  let mut seen : Std.HashMap (Nat × Bool × List Nat) (Nat × Nat) := {}
  let mut copies := #[]
  for h : pc in [:p.code.size] do
    let .step (.scalar dst (.project root path)) .. := p.code[pc] | continue
    unless root < args && stable root do continue
    let input := if path.indirect then slots.get[root]!.sharedReferenceInput else p.graph.fixedInputs[root]!
    unless input && slots.get[dst]!.ty == .word do continue
    let key := (root,path.indirect,path.fieldsRev)
    if let some (start,home) := seen[key]? then
      if p.occupiedAt pc home then
        if pc - start > budget then continue
        let loops := info.get
        let some region := loops.directOwners[pc]?.bind (loops.regions[·]?) | continue
        if region.contains start then continue
        copies := copies.push (pc,home)
        budget := budget - (pc-start)
        continue
    if args ≤ dst && slots.get[dst]!.placeHome.isNone && !p.occupiedAt 0 dst then
      seen := seen.insert key (pc,dst)
  if copies.isEmpty then return #[]
  let mut writes := Array.replicate slots.get.size 0
  for ins in p.code do
    let .step op .. := ins | continue
    let some changed := writes? kept op | return #[]
    for i in changed do writes := writes.modify i (· + 1)
  return copies.filter fun (_,i) => writes[i]! == 1

def lower (p : CheckedProc) (kept : InputPlan) (summary : String → CallSummary)
    (stable? : Option (Nat → Bool) := none) : CheckedProc := Id.run do
  let fields := stable?.elim #[] (capturedFields p kept)
  let mut code := p.code
  for (pc,home) in fields do
    let .step (.scalar dst _) yes no := code[pc]! | continue
    code := code.set! pc (.step (.set dst (.reg home)) yes no)
  let mut changed := !fields.isEmpty
  let some states := origins p kept
    | return if changed then p.withCode code (kept.getD · []) else p
  let slots := p.decl.indexedSlots.get
  let snapshots := borrowedSnapshots p slots summary
  for h : pc in [:p.code.size] do
    let .step op yes no := p.code[pc] | continue
    -- Retain the checked read at its original site. Once no address
    -- escapes, native dead-store elimination can remove the copy.
    if let .borrow dst src path := op then
      if let some loc := snapshots[src]? then
        code := code.set! pc (.step (.borrow dst loc.base (loc.path.extend path.fieldsRev)) yes no)
        changed := true
        continue
    let some replacement := states[pc]!.bind (observation slots · op) | continue
    code := code.set! pc (.step replacement yes no)
    changed := true
  let refs := slots.map (fun s => s.ty matches .ref _)
  let live := liveAddresses p code refs
  for pc in [:code.size] do
    let .step op yes _ := code[pc]! | continue
    match op with
    | .borrow dst .. =>
      unless live.contains (.result pc dst true) do
        code := code.set! pc (.jump yes)
        changed := true
    | .drop i =>
      -- Eliding a local borrow can leave one incoming edge vacant.
      -- An explicit loan end handles both edges without disposing the target.
      if refs[i]! && i ≥ p.decl.args.length then
        code := code.set! pc (.step (.endLoans [i]) yes yes)
    | _ => pure ()
  return if changed then p.withCode code (kept.getD · []) else p

end Vive.Core.Borrows
