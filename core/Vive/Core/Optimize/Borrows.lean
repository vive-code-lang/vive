-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership
import Vive.Core.DeferredIndex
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

private def retained (writes : List Nat) (facts : Facts) :=
  facts.filter fun (i,loc) => !writes.contains i && !writes.contains loc.base

/-- A single write compares both homes directly. Repeated membership
    queries for wider writes share an index. -/
private def indexed (writes : List Nat) (facts : Facts) : Facts := match writes with
  | [] => facts
  | [slot] => facts.filter fun (i,loc) => i != slot && loc.base != slot
  | _ => Vive.Analysis.withMembers (2*facts.length) writes fun changed =>
    facts.filter fun (i,loc) => !changed i && !changed loc.base

@[csimp] private theorem retained_eq : retained = indexed := by
  funext writes facts
  unfold indexed retained
  split
  · simp
  · congr 1
    funext ⟨i,loc⟩
    apply Bool.eq_iff_iff.mpr
    simp
  · rfl

/-- Calls can replace actuals on either exit. Failed preflight made no call. -/
private def send (before after : Facts) (call : Bool) (edges : List (Nat × SSA.Exit)) : List (Nat × Facts) :=
  edges.map fun (dst,exit) =>
    (dst,if exit == .success || (call && exit == .refusal) then after else before)

private def origins (p : CheckedProc) (kept : InputPlan) : Option (Array (Option Facts)) := do
  guard <| p.code.any fun i => i matches .step (.borrow ..) ..
  -- Every place fact names a loan and a base from a borrow. Ordinary
  -- scalar assignments to unrelated slots preserve all such facts.
  let tracked := p.code.foldl (init := Array.replicate p.graph.fixedInputs.size false) fun slots ins =>
    match ins with
    | .step (.borrow dst src _) .. => (slots.set! dst true).set! src true
    | _ => slots
  let changes : Array (Option (List Nat)) := p.code.map fun ins =>
    match ins with
    | .step op .. =>
      if op matches .borrow .. then some [] else (writes? kept op).map (·.filter (tracked[·]!))
    | _ => some []
  Vive.Analysis.forward p.code.size [] meet fun pc before =>
    let ins := p.code[pc]!
    let after := match ins with
      | .step (.borrow dst src path) .. =>
        let parent := if path.indirect then before.lookup src else none
        let place := parent.elim ⟨src,path⟩ (·.extend path.fieldsRev)
        (dst,place) :: retained [dst] before
      | _ => changes[pc]!.elim [] (retained · before)
    send before after (ins matches .step (.call ..) ..) (SSA.successors ins)

private def whole (facts : Facts) (loan : Nat) : Option Nat := do
  let loc ← facts.lookup loan
  guard (!loc.path.indirect && loc.path.fieldsRev.isEmpty)
  return loc.base

/-- Keep the checked read at its original site. Redirecting all its loans
    lets native dead-store elimination remove a redundant snapshot. -/
private def observation (slots : Array Slot) (snapshots : Std.HashMap Nat Location)
    (facts : Facts) : Op → Option Op
  -- Copying an address retains its immediate lender across a join.
  | .borrow _ _ ⟨true,[]⟩ => none
  | .borrow dst src path => do
    let origin ← snapshots[src]? <|> if path.indirect then facts.lookup src else none
    return .borrow dst origin.base (origin.path.extend path.fieldsRev)
  | .scalar dst (.project loan ⟨true,fields⟩) => do
    let origin ← facts.lookup loan
    return Op.readPlace dst origin.base slots[dst]!.ty (origin.path.extend fields)
  | op => observeStorage (whole facts) op

private structure Demand where
  values : List SSA.Value := []
  homes : Std.HashSet Nat := {}

/-- Reference definitions keep their PCs under projection. Compute liveness
    on the rewritten uses before rebuilding SSA. A fallible cell lookup
    retains its original access and refusal even when its result is unused. -/
private def liveAddresses (p : CheckedProc) (body : Array Instr) (refs : Array Bool) : Array Bool := Id.run do
  let mut demand : Demand := {}
  for h : pc in [:body.size] do
    match body[pc] with
    | .step (.borrow _ src _) .. =>
      if refs[src]! && (p.graph.valueAt? pc src).isNone then
        demand := {demand with homes := demand.homes.insert src}
    | .step (.drop _) .. => pure ()
    | .step op .. =>
      demand := op.foldOperands demand (fun d role i =>
        if role == .write || role == .clear || !refs[i]! then d else
        match p.graph.valueAt? pc i with
        | some v => {d with values := v :: d.values}
        | none => if role == .actual then d else {d with homes := d.homes.insert i}) (fun d _ => d)
    | .ret _ =>
      for use in p.graph.sites[pc]!.returns do
        if refs[use.home]! then demand := {demand with values := use.value :: demand.values}
    | _ => pure ()
  let mut todo := demand.values
  -- Projection can introduce an unnamed base. Keep every borrow of that
  -- home until the rewritten graph can assign names to its reads.
  unless demand.homes.isEmpty do
    for h : pc in [:body.size] do
      if let .step (.borrow dst ..) .. := body[pc] then
        if demand.homes.contains dst then todo := .result pc dst true :: todo
  -- A borrow defines one address at its PC. Expand a join only once.
  let mut live := Array.replicate body.size false
  let mut joins : Std.HashMap SSA.Value (List SSA.Value) := {}
  for param in p.graph.parameters do
    if param.value.home?.any (fun i => refs[i]!) then
      joins := joins.insert param.value param.inputs
  while !todo.isEmpty do
    let v :: rest := todo | break
    todo := rest
    match v with
    | .param .. =>
      if let some parents := joins[v]? then
        joins := joins.erase v
        todo := parents ++ todo
    | .result pc _ true =>
      let .step (.borrow _ src _) .. := body[pc]! | continue
      if live[pc]! then continue
      live := live.set! pc true
      if refs[src]! then
        if let some parent := p.graph.valueAt? pc src then todo := parent :: todo
    | _ => pure ()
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
  let info := deferredIndex fun _ => Loops.discover p
  -- Charge the added scalar live ranges to the original instruction and slot counts.
  let mut budget := p.code.size + p.graph.fixedInputs.size
  let mut seen : Std.HashMap (Nat × Bool × List Nat) (Nat × Nat) := {}
  let mut copies := #[]
  for h : pc in [:p.code.size] do
    let .step (.scalar dst (.project root path)) .. := p.code[pc] | continue
    if root ≥ args then continue
    let input := if path.indirect then slots.get[root]!.sharedReferenceInput else p.graph.fixedInputs[root]!
    unless input && slots.get[dst]!.ty == .word do continue
    let key := (root,path.indirect,path.fieldsRev)
    if let some (start,home) := seen[key]? then
      if p.occupiedAt pc home then
        if pc - start > budget || !stable root then continue
        let some region := info.get.owner? pc | continue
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
  if let some states := origins p kept then
    let slots := p.decl.indexedSlots.get
    let snapshots := borrowedSnapshots p slots summary
    for h : pc in [:p.code.size] do
      let .step op yes no := p.code[pc] | continue
      let some replacement := observation slots snapshots (states[pc]!.getD []) op | continue
      code := code.set! pc (.step replacement yes no)
      changed := true
    let args := p.decl.args.length
    let refs := slots.map (fun s => s.ty matches .ref _)
    let live := liveAddresses p code refs
    for pc in [:code.size] do
      let .step op yes _ := code[pc]! | continue
      match op with
      | .borrow .. =>
        unless live[pc]! do
          code := code.set! pc (.jump yes)
          changed := true
      | .drop i =>
        -- Eliding a local borrow can leave one incoming edge vacant.
        -- An explicit loan end handles both edges without disposing the target.
        if refs[i]! && i ≥ args then
          code := code.set! pc (.step (.endLoans [i]) yes yes)
      | _ => pure ()
  return if changed then p.withCode code (kept.getD · []) else p

end Vive.Core.Borrows
