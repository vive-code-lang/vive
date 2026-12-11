-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Analysis.Flow.Solver
import Vive.Core.Optimize.CallIndex
import Vive.Core.Optimize.Loops.Info

namespace Vive.Core.Borrows

/-- The original object, or a path into it. Equal contents in another home
    never make it a substitute for this address. -/
structure Location where
  base : Nat
  path : PlacePath := {}
  deriving BEq, Inhabited, Repr

private abbrev Facts := List (Nat × Location)

private def meet (a b : Facts) : Facts := a.filter fun (i,loc) => b.lookup i == some loc

private def written (op : Op) : List Nat :=
  op.foldOperands [] (fun xs role i => match role with
    | .write | .update | .take | .clear => i :: xs
    | _ => xs) (fun xs _ => xs)

private structure Transfer where
  writes : List Nat := []
  /-- A field projection extends its parent's path when the parent is known. -/
  borrow : Option (Nat × Location) := none
  clearAll : Bool := false
  deriving Inhabited

private def transfer (kept : InputPlan) (op : Op) : Transfer := match op with
  | .borrow dst src path => ⟨[dst],some (dst,⟨src,path⟩),false⟩
  | .call name _ args _ => {writes := kept.writes name args}
  | .bank .cleanup => {clearAll := true}
  | _ => {writes := written op}

private def retained (writes : List Nat) (facts : Facts) :=
  facts.filter fun (i,loc) => !writes.contains i && !writes.contains loc.base

/-- Wide releases and calls can invalidate many outstanding places. -/
private def indexed (writes : List Nat) (facts : Facts) :=
  if (writes.drop 3).isEmpty || (facts.drop 3).isEmpty then retained writes facts else
    let slots := Std.HashSet.ofList writes
    facts.filter fun (i,loc) => !slots.contains i && !slots.contains loc.base

@[csimp] private theorem retained_eq : retained = indexed := by
  funext writes facts
  unfold indexed
  split
  · rfl
  · simp only [retained, Std.HashSet.contains_ofList]

private def Transfer.apply (t : Transfer) (facts : Facts) : Facts := Id.run do
  if t.clearAll then return []
  let out := if t.writes.isEmpty then facts else retained t.writes facts
  let some (dst,loc) := t.borrow | return out
  if loc.path.indirect then
    if let some parent := facts.lookup loc.base then
      return (dst,{parent with path := parent.path.extend loc.path.fieldsRev}) :: out
  return (dst,loc) :: out

/-- Intersect exact places on incoming edges. An ordinary call can replace
    actuals on either exit. A failed window preflight made no call. -/
private def origins (p : CheckedProc) (kept : InputPlan) : Option (Array (Option Facts)) := do
  guard <| p.code.any fun i => i matches .step (.borrow ..) ..
  let transfers := p.code.map fun i => match i with
    | .step op .. => transfer kept op
    | _ => {}
  Vive.Analysis.forward p.code.size [] meet fun pc before =>
    let ins := p.code[pc]!
    let after := transfers[pc]!.apply before
    (SSA.successors ins).map fun (dst,exit) => (dst, match exit,ins with
      | .preflight,_ => before
      | .refusal,.step (.call ..) .. => after
      | .refusal,_ => before
      | _,_ => after)

private def whole (facts : Facts) (loan : Nat) : Option Nat := do
  let loc ← facts.lookup loan
  guard (!loc.path.indirect && loc.path.fieldsRev.isEmpty)
  return loc.base

/-- Observations that can read through a shared loan of the entire storage object. -/
def observeStorage (resolve : Nat → Option Nat) : Op → Option Op
  | .len d r => return .len d (← resolve r)
  | .load d r i => return .load d (← resolve r) i
  | .capacity d r => return .capacity d (← resolve r)
  | .slen d r => return .slen d (← resolve r)
  | .scap d r => return .scap d (← resolve r)
  | .sfind d r i n => return .sfind d (← resolve r) i n
  | .smask d r i => return .smask d (← resolve r) i
  | .shas r i => return .shas (← resolve r) i
  | .borrowCell d r i => return .borrowCell d (← resolve r) i
  | .openSpan d r i n => return .openSpan d (← resolve r) i n
  | .openSlice d r i n => return .openSlice d (← resolve r) i n
  | _ => none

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

/-- No reference can leave the call, and no effect can distinguish the
    address of a copied value from that of its immutable source. -/
private def observer? (p : CheckedProc) (slots : Array Slot) (summary : String → CallSummary)
    (op : Op) : Option CallSummary := do
  let .call name _ args [] := op | none
  let formals ← p.graph.calls[name]?
  for i in args, f in formals do
    guard (f.sharedReference || slots[i]!.ty.isScalar)
  let s := summary name
  guard (s.readOnly || (s.indexedReads?.isSome && s.readOnlyForShared))
  return s

private inductive UseAtCall where
  | unused
  | once (start pc : Nat)
  | repeated
  deriving Inhabited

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
  let mut runs := Array.replicate slots.size UseAtCall.unused
  let mut start := 0
  for s in slots do
    if let some (parent,_) := s.placeHome then uses := uses.modify parent (· + 1)
  for h : pc in [:p.code.size] do
    let .step op .. := p.code[pc] | continue
    let observer := observer? p slots summary op
    if let some s := observer then
      if let .call _ _ args _ := op then
        -- An actual bound to a field can overwrite its enclosing value.
        let first := if args.any (fun i => slots[i]!.placeHome.isSome) then pc else max start p.graph.heads[pc]!
        for i in args, pos in [:args.length] do
          if slots[i]!.ty.isLoan then
            let indexed := (s.indexedReads?.getD 0).testBit pos
            if !indexed && !s.readOnly then uses := uses.modify i (· + 1)
            runs := runs.modify i fun | .unused => .once (if indexed then first else pc) pc | _ => .repeated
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
    uses := op.foldOperands uses
      (fun counts role i =>
        if observer.isSome && role == .actual && slots[i]!.ty.isLoan then counts
        else counts.modify i (· + 1))
      (fun counts arg => match arg with | .reg i => counts.modify i (· + 1) | .lit .. => counts)
  let mut found := {}
  for (src,dst,atLoan) in loans do
    -- The only two uses of the snapshot are its definition and this borrow.
    -- The only use of the reference outside an observer or a loan end is its definition.
    if uses[src]! == 2 && uses[dst]! == 1 then
      let some (atCopy,origin) := sources[src]? | continue
      let immutable := origin.path.indirect && origin.base < n && slots[origin.base]!.sharedReferenceInput
      unless immutable do
        let .once first atCall := runs[dst]! | continue
        unless aggregate src && first ≤ atCopy && atCopy < atLoan && atLoan < atCall do continue
      found := found.insert src origin
  return found

/-- A single producer of a vacant local supplies its value wherever the
    checker finds the slot occupied. Find loads of the same field inside a
    loop that has already observed it before entry. -/
private def capturedFields (p : CheckedProc) (kept : InputPlan) (stable : Nat → Bool) :
    Array (Nat × Nat) := Id.run do
  let slots := Thunk.mk fun _ => p.decl.slots.toArray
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
    let t := transfer kept op
    if t.clearAll then return #[]
    for i in t.writes do writes := writes.modify i (· + 1)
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
  let slots := p.decl.slots.toArray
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
