-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.BitClosure
import Vive.ControlFlow.Forest
import Vive.Core.IR.Program

/-! The caller lends the entry handles for the duration of a projected C call.
    Pointers read *through* those handles may expire at a native callback.
    Check this binding-specific lifetime before optimization can move reads. -/
namespace Vive.HostView

open Core

/-- Bit 0 denotes a projection made in this procedure (or a callee). Bit i+1
    denotes its ith host input. An origin in `crossed` has passed a callback
    on some path, so reading it requires that origin to be an entry handle. -/
private structure Loan where
  origins : BitMask := 0
  crossed : BitMask := 0
  projected : String := ""
  barrier : String := ""
  deriving BEq, Inhabited

private def Loan.join (a b : Loan) : Loan :=
  let witness := if a.crossed.contains 0 then a else if b.crossed.contains 0 then b
    else if a.origins.contains 0 then a else b
  ⟨a.origins ||| b.origins, a.crossed ||| b.crossed,witness.projected,witness.barrier⟩

private def Loan.invalidate (a : Loan) (site : String) : Loan := {a with crossed := a.origins, barrier := site}

private def Loan.instantiate (loan : Loan) (args : Array Loan) (site : String) : Loan := Id.run do
  let mut actual := {loan with origins := loan.origins &&& 1, crossed := loan.crossed &&& 1}
  let mut pending := loan.origins >>> 1
  while pending != 0 do
    let bit := Analysis.BitClosure.lowest pending
    let i := bit.log2
    let arg := args[i]!
    actual := actual.join (if loan.crossed.contains (i+1) then arg.invalidate site else arg)
    pending := pending - bit
  return actual

/-- A write shares all other reaching definitions with predecessor sites.
    The index contains host formals and locally observed projections only. -/
private structure State where
  loans : Std.TreeMap Nat Loan := {}
  invalidated : Bool := false
  deriving Inhabited

private def State.loan (s : State) (i : Nat) := s.loans.getD i {}

-- Witness locations describe one path. Only origin bits participate in convergence.
private instance : BEq State where
  beq a b := a.invalidated == b.invalidated && a.loans.size == b.loans.size &&
    a.loans.all fun i x => (b.loans.get? i).any fun y =>
      x.origins == y.origins && x.crossed == y.crossed

private def State.join (a b : State) : State :=
  ⟨b.loans.foldl (fun m i v => m.insert i ((a.loan i).join v)) a.loans, a.invalidated || b.invalidated⟩

/-- Discard local projections before joining paths to a shared return.
    The ordered map puts formals before locals. -/
private def State.formals (s : State) (width : Nat) : State := Id.run do
  let mut loans : Std.TreeMap Nat Loan := {}
  for (i,v) in s.loans do
    if i ≥ width then break
    loans := loans.insert i v
  return {s with loans}

private def State.afterCall (state exit : State) (indices : Array Nat) (args : Array Loan)
    (site : String) : State := Id.run do
  let mut loans := state.loans
  if exit.invalidated then loans := loans.map (fun _ x => x.invalidate site)
  for h : i in [:indices.size] do
    loans := loans.insert indices[i] ((exit.loan i).instantiate args site)
  return ⟨loans, state.invalidated || exit.invalidated⟩

private structure Summary where
  needsRoot : BitMask := 0
  success : Option State := none
  refusal : Option State := none
  deriving BEq, Inhabited

private def Summary.onReturn (s : Summary) (ok : Bool) (state : State) : Summary :=
  let merge := fun opts : Option State => some (opts.elim state (State.join state))
  if ok then {s with success := merge s.success} else {s with refusal := merge s.refusal}

private def nativeInvalidates (preserves : List String) : NativeLeaf → Bool
  | .external symbol => !preserves.contains symbol
  | .linked _ | .assembly _ | .indirect _ => true
  | .ambient _ | .region .. => false

/-- Only formals and observed host slots need reaching definitions. Number
    formals first, in the order used by the callee's origin mask. -/
private structure Handles where
  formals : Nat := 0
  names : Array String := #[]
  index : Array (Option Nat) := #[]

private def Handles.find? (h : Handles) (slot : Nat) := (h.index[slot]?).join

private def inputs (p : CheckedProc) : Handles × State := Id.run do
  let slots := p.decl.slots
  unless slots.any (·.ty.isHostBorrow) do return ({},{})
  let mut observed := Array.replicate slots.length false
  for ins in p.code do
    if let .step op .. := ins then
      observed := op.foldOperands observed (fun seen role slot =>
        match role with
        | .write | .clear => seen
        | _ => seen.set! slot true) fun seen _ => seen
  let args := p.decl.args.length
  let mut handles : Handles := {index := Array.replicate slots.length none}
  let mut start : State := {}
  for (s,slot) in slots.zipIdx do
    if !s.ty.isHostBorrow || (slot ≥ args && !observed[slot]!) then continue
    let i := handles.names.size
    handles := {handles with names := handles.names.push s.name, index := handles.index.set! slot (some i)}
    if slot < args then
      handles := {handles with formals := i+1}
      if s.live then start := {start with loans := start.loans.insert i {origins := BitMask.bit (i+1)}}
  return (handles,start)

private def Handles.require (h : Handles) (site : String) (i : Nat) (loan : Loan)
    (required : BitMask) : Result BitMask := do
  if required.contains 0 then
    let barrier := if loan.barrier.isEmpty then site else loan.barrier
    throw s!"{site}: '{h.names[i]!}' may be a host projection invalidated by a native call. Projected at {loan.projected}, call at {barrier}. Project it again from the root."
  pure required

/-- Check reads against the input even if an operand also writes the slot.
    A copy or move retains its origin. Other host writes are projections. -/
private def primitive (h : Handles) (site : String) (op : Core.Op) (state : State) :
    Result (Nat × State) := do
  let loan := match op with
    | .move src _ | .scalar _ (.copy src) => (h.find? src).elim {} state.loan
    | _ => {origins := 1, projected := site : Loan}
  let discard := op matches .drop _
  let (loans,reads) := op.foldOperands (state.loans,([] : List Nat)) (fun acc role slot =>
    match h.find? slot with
    | none => acc
    | some i =>
      let (ls,rs) := acc
      match role with
      | .write => (ls.insert i loan,rs)
      | .clear => (ls.erase i,rs)
      | .take => (ls.erase i,if discard then rs else i :: rs)
      | .read | .address | .update => (ls,i :: rs)
      | .actual => acc) fun acc _ => acc
  let mut needs := 0
  for i in reads do
    let prev := state.loan i
    needs := needs ||| (← h.require site i prev prev.crossed)
  return (needs,{state with loans})

private def summarize (p : CheckedProc) (preserves : List String)
    (known : Std.HashMap String Summary) : Result Summary := do
  if let some leaf := p.decl.nativeLeaf then
    if p.decl.args.any (·.ty.isHostBorrow) then throw s!"'{p.decl.name}': projected host arguments need a checked body"
    let exit := some {invalidated := nativeInvalidates preserves leaf : State}
    return {success := exit, refusal := exit}
  let (handles,start) := inputs p
  let site := fun (pc : Nat) => (p.decl.body[pc]?.map (·.location)).getD p.decl.location
  let mut summary : Summary := {}
  let mut facts := (Array.replicate p.code.size none).set! 0 (some start)
  let mut work := [0]
  while true do
    let pc :: rest := work | break
    work := rest
    let state := facts[pc]!.get!
    let mut edges := []
    match p.code[pc]! with
    | .fault => pure ()
    | .ret ok => summary := summary.onReturn ok state
    | .jump dst => edges := [(dst,state)]
    | .step (.call name _ actuals windows) yes no =>
      let callee := known.getD name {}
      let indices := (actuals.filterMap handles.find?).toArray
      let args := indices.map state.loan
      for h : j in [:indices.size] do
        let i := indices[j]
        let loan := args[j]!
        let needed := if callee.needsRoot.contains (j+1) then loan.origins else loan.crossed
        summary := {summary with needsRoot := summary.needsRoot ||| (← handles.require (site pc) i loan needed)}
      if let some exit := callee.success then edges := [(yes,state.afterCall exit indices args (site pc))]
      if let some exit := callee.refusal then edges := (no,state.afterCall exit indices args (site pc)) :: edges
      if !windows.isEmpty then edges := (no,state) :: edges
    | .step op yes no =>
      let (needs,out) ← if handles.names.isEmpty then pure (0,state) else primitive handles (site pc) op state
      summary := {summary with needsRoot := summary.needsRoot ||| needs}
      edges := [(yes,out)]
      if op.canTakeFailure then edges := (no,state) :: edges
    for (dst,out) in edges do
      let out := if handles.names.size > handles.formals && (p.code[dst]! matches .ret _) then
        out.formals handles.formals else out
      let prev := facts[dst]!
      if prev == some out then continue
      let merged := some (prev.elim out (State.join out))
      if prev != merged then
        facts := facts.set! dst merged
        work := dst :: work
  return summary

/-- A helper's summary records which of its inputs must survive a callback
    and the possible origins of each host formal on each ordinary return.
    Solve in callee-first order, iterating only recursive components. No
    specialization by alias combinations or runtime checks are needed. -/
def checkInvalidation (graph : Checked) (root : String) (preserves : List String) : Result Unit := do
  let procs := graph.procs.toArray
  unless procs.any (fun p => p.decl.nativeLeaf.any (nativeInvalidates preserves)) do return ()
  let ids := Std.HashMap.ofList (graph.procs.map (·.decl.name)).zipIdx
  let some i := ids[root]? | throw s!"unknown procedure '{root}'"
  unless procs[i]!.decl.args.any (·.ty.isHostBorrow) do return ()
  let calls ← procs.mapM fun p => do
    if p.decl.nativeLeaf.isSome then return []
    let flow ← p.graph.flow.get
    flow.calls.mapM fun (name, _) => (ids[name]?).elim (.error s!"unknown procedure '{name}'") .ok
  let mut known := {}
  for component in (Vive.ControlFlow.components? calls).get! do
    let recursive := component.length > 1 || component.any (fun j => calls[j]!.contains j)
    let mut changed := true
    while changed do
      changed := false
      for j in component do
        let p := procs[j]!
        let s ← summarize p preserves known
        if known[p.decl.name]? != some s then
          known := known.insert p.decl.name s
          changed := recursive

end Vive.HostView
