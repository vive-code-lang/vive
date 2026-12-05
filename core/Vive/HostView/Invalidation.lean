-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow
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
  origins : Nat := 0
  crossed : Nat := 0
  projected : String := ""
  barrier : String := ""
  deriving BEq, Inhabited

private def Loan.join (a b : Loan) : Loan :=
  let witness := if a.crossed.testBit 0 then a else if b.crossed.testBit 0 then b
    else if a.origins.testBit 0 then a else b
  ⟨a.origins ||| b.origins, a.crossed ||| b.crossed,witness.projected,witness.barrier⟩

private def Loan.invalidate (a : Loan) (site : String) : Loan := {a with crossed := a.origins, barrier := site}

private def Loan.instantiate (loan : Loan) (args : Array Loan) (site : String) : Loan := Id.run do
  let mut actual := {loan with origins := loan.origins &&& 1, crossed := loan.crossed &&& 1}
  for h : i in [:args.size] do
    if loan.origins.testBit (i+1) then
      let arg := args[i]
      actual := actual.join (if loan.crossed.testBit (i+1) then arg.invalidate site else arg)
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
    a.loans.foldl (fun ok i x => ok && (b.loans.get? i).any fun y =>
      x.origins == y.origins && x.crossed == y.crossed) true

private def State.join (a b : State) : State :=
  ⟨b.loans.foldl (fun m i v => m.insert i ((a.loan i).join v)) a.loans, a.invalidated || b.invalidated⟩

private def State.afterCall (state exit : State) (indices : Array Nat) (site : String) : State := Id.run do
  let args := indices.map state.loan
  let mut loans := state.loans
  if exit.invalidated then loans := loans.map (fun _ x => x.invalidate site)
  for h : i in [:indices.size] do
    loans := loans.insert indices[i] ((exit.loan i).instantiate args site)
  return ⟨loans, state.invalidated || exit.invalidated⟩

private structure Summary where
  needsRoot : Nat := 0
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

/-- Track only host slots. A primitive projection starts a new loan. Moving or
    copying a handle retains its origin. Refusal keeps the incoming state. -/
private def onSuccess (op : Core.Op) (state : State) (index : Nat → Option Nat) (site : String) : State := Id.run do
  let loan := match op with
    | .move src _ | .scalar _ (.copy src) => (index src).elim {} state.loan
    | _ => {origins := 1, projected := site : Loan}
  let loans := op.foldOperands state.loans (fun ls role slot =>
    match role, index slot with
    | .write, some i => ls.insert i loan
    | .clear, some i | .take, some i => ls.erase i
    | _, _ => ls) fun ls _ => ls
  return {state with loans}

private def summarize (p : CheckedProc) (preserves : List String)
    (known : Std.HashMap String Summary) : Result Summary := do
  let slots := p.decl.slots.zipIdx.filter (fun (s, _) => s.ty.isHostBorrow)
  let args := p.decl.args.countP (·.ty.isHostBorrow)
  if let some leaf := p.decl.nativeLeaf then
    if args > 0 then throw s!"'{p.decl.name}': projected host arguments need a checked body"
    let exit := some {invalidated := nativeInvalidates preserves leaf : State}
    return {success := exit, refusal := exit}
  let mut observed : Std.HashSet Nat := {}
  if !slots.isEmpty then
    for ins in p.code do
      if let .step op .. := ins then
        observed := op.foldOperands observed (fun set role slot =>
          match role with
          | .write | .clear => set
          | _ => set.insert slot) fun set _ => set
        if let .call _ _ actuals _ := op then
          for slot in actuals do observed := observed.insert slot
  let handles := slots.toArray
  let mut slotsById : Std.HashMap Nat Nat := {}
  let mut start : Std.TreeMap Nat Loan := {}
  for h : i in [:handles.size] do
    let (s,slot) := handles[i]
    if i < args || observed.contains slot then slotsById := slotsById.insert slot i
    if i < args && s.live then start := start.insert i {origins := 1 <<< (i+1)}
  let index := fun i => slotsById[i]?
  let site := fun (pc : Nat) => (p.decl.body[pc]?.map (·.location)).getD p.decl.location
  let check := fun (pc i : Nat) (loan : Loan) (required : Nat) => do
    if required.testBit 0 then
      let barrier := if loan.barrier.isEmpty then site pc else loan.barrier
      throw s!"{site pc}: '{handles[i]!.1.name}' may be a host projection invalidated by a native call. Projected at {loan.projected}, call at {barrier}. Project it again from the root."
    pure required
  let mut summary : Summary := {}
  let mut facts := (Array.replicate p.code.size none).set! 0 (some (State.mk start false))
  let mut work := [0]
  while true do
    let pc :: rest := work | break
    work := rest
    let state := facts[pc]!.get!
    let mut edges := []
    match p.code[pc]! with
    | .fault => pure ()
    | .ret ok =>
      summary := summary.onReturn ok {state with loans := state.loans.filter (fun i _ => i < args)}
    | .jump dst => edges := [(dst,state)]
    | .step (.call name _ actuals windows) yes no =>
      let callee := known.getD name {}
      let indices := (actuals.filterMap index).toArray
      for h : j in [:indices.size] do
        let i := indices[j]
        let loan := (state.loan i)
        let needed := if callee.needsRoot.testBit (j+1) then loan.origins else loan.crossed
        summary := {summary with needsRoot := summary.needsRoot ||| (← check pc i loan needed)}
      if let some exit := callee.success then edges := [(yes,state.afterCall exit indices (site pc))]
      if let some exit := callee.refusal then edges := (no,state.afterCall exit indices (site pc)) :: edges
      if !windows.isEmpty then edges := (no,state) :: edges
    | .step op yes no =>
      let mut out := state
      if !handles.isEmpty then
        let reads := op.foldOperands [] (fun ls role slot =>
          match role, index slot with
          | .read, some i | .address, some i | .update, some i | .take, some i => i :: ls
          | _, _ => ls) fun ls _ => ls
        unless op matches .drop _ do
          for i in reads do
            summary := {summary with needsRoot := summary.needsRoot ||| (← check pc i (state.loan i) (state.loan i).crossed)}
        out := onSuccess op state index (site pc)
      edges := [(yes,out)]
      if op.canTakeFailure then edges := (no,state) :: edges
    for (dst,out) in edges do
      let prev := facts[dst]!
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
