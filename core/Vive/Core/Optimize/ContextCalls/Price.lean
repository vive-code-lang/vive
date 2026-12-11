-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.BodyFlow
import Vive.Core.Optimize.Constants
import Vive.Core.Optimize.ContextCalls.Groups

/-! Estimate how much work a package unit imports when every call to a
    dispatcher supplies a literal context. -/
namespace Vive.Core.ContextCalls

/-- The index visits each body once. Grouping by tuple keeps its sites
    adjacent, so one pass suffices without a second index of names. -/
private def Group.callers (g : Group) : Nat := Id.run do
  let mut prior := none
  let mut count := 0
  for s in g.sites do
    let name := s.caller.decl.name
    if prior != some name then
      prior := some name
      count := count + 1
  return count

/-- Each tuple carries the number of distinct caller bodies using it.
    Only consider a private dispatcher when every site supplies literals. -/
def CallIndex.supplied? (index : CallIndex) (q : CheckedProc) : Option (List (Arguments × Nat)) :=
  match groups (index.rows q true) with
  | [] => none
  | contexts => some (contexts.map fun g => (g.arguments,g.callers))

/-- Charge for the dynamic integer operations on all reachable forward
    paths. A conditional charges for its test and both arms. -/
private def scalarWork? (formals : Array Slot) (worker : CheckedProc) (reduced : Bool) (live : Array Bool) : Option Nat := do
  let refuses := fun (i : Nat) => worker.code[i]? matches some (.ret false)
  let fresh := fun (d : Nat) => !formals[d]?.any (·.live)
  let mut success := false
  let mut cost := 0
  for h : pc in [:live.size] do
    unless live[pc] do continue
    match worker.code[pc]! with
    | .step (.set d _) yes _ => guard (fresh d && pc < yes)
    | .step (.divmod x y (.lit _) (.lit b)) yes _ => guard (b != 0 && fresh x && fresh y && pc < yes)
    | .step (.scalar d (.integer ..)) yes no =>
      guard (fresh d && pc < yes && pc < no)
      cost := cost + 1
    | .step (.scalar d (.wordOfBool ..)) yes _ | .step (.select _ d ..) yes _
    | .step (.bin _ d _ _) yes _ | .step (.countZeros _ d _) yes _ =>
      guard (fresh d && pc < yes)
      cost := cost + 1
    | .jump dst => guard (pc < dst)
    | .step (.cmp ..) yes no =>
      guard (pc < yes && pc < no && (reduced || refuses yes || refuses no))
      cost := cost + 1
    | .ret ok => success := success || ok
    | _ => failure
  guard success
  return cost

private def liveCount (flow : ProcFlow) : Nat :=
  if flow.allReachable then flow.live.size else flow.live.countP id

/-- Price the dynamic operations if every supplied context reduces to
    forward scalar work. Otherwise charge the smaller reachable
    bodies whose remaining calls fit the supplied predicate. -/
def residualPrice? (q : CheckedProc) (contexts : List (Arguments × Nat)) (budget : Nat)
    (cheap : String → Bool) : Option Nat := do
  guard (!q.decl.cold && q.decl.nativeLeaf.isNone)
  guard (contexts.length ≤ budget)
  let original := liveCount (← q.bodyFlow.toOption)
  let formals := q.decl.args.toArray
  let simple := q.decl.args.countP (!·.live) == 1 && q.decl.slots.all (·.ty.isScalar)
  let mut scalar := if simple then some 0 else none
  let mut price := 0
  let mut additional := 0
  for (args,callers) in contexts do
    let facts ← Optimizer.WordPropagation.analyze q {} args.seed
    let worker := facts.materialize {}
    let flow ← worker.bodyFlow.toOption
    let size := liveCount flow
    if let some work := scalar then
      if let some cost := scalarWork? formals worker (size < original) flow.live then
        -- Each further caller body may embed its own copy. Bound that
        -- added work by the original body, as for private clones.
        additional := additional + (callers - 1) * cost
        let charge := work + max 1 cost
        guard (charge ≤ budget)
        scalar := if additional ≤ original then some charge else none
      else scalar := none
    price := if size < original then price + size else budget + 1
    unless scalar.isSome do
      guard (price ≤ budget)
      guard (flow.calls.all fun (n,_) => cheap n)
  return scalar.getD price

end Vive.Core.ContextCalls
