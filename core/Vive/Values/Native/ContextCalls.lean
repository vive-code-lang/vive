import Std.Data.HashMap
import Vive.Values.ScalarInputs.WordActual

/-! Inlining at a bounded set of private call sites exposes literal arguments
    and shared caller state to the native compiler. -/
namespace Vive.Values.Native.ContextCalls

abbrev Plan := List (String × List Nat)

private structure Site where
  pc : Nat
  callee : String
  args : List Nat

private def calls (p : CheckedProc) : List Site := Id.run do
  let mut sites := []
  for pc in [:p.code.size] do
    if let .step (.call name _ args _) .. := p.code[pc]! then
      sites := ⟨pc, name, args⟩ :: sites
  return sites.reverse

/-- The interval is a cost hint. Control flow and all checked calls stay intact. -/
private def backedge (pc : Nat) : Instr → Option Nat
  | .jump target => if target < pc then some target else none
  | .step _ yes no => if min yes no < pc then some (min yes no) else none
  | _ => none

private def boundedWorker (p : Checked) (name : String) (limit : Nat) : Option CheckedProc := do
  let worker ← p.findProc? name
  guard (worker.decl.isPrivate && worker.decl.foreignSymbol.isNone && worker.code.size ≤ limit)
  for pc in [:worker.code.size] do
    guard ((backedge pc worker.code[pc]!).isNone)
  return worker

private def differ (p : CheckedProc) (first other : Site) : Bool :=
  (first.args.zip other.args).any fun (a,b) =>
    a != b && ((ScalarInputs.wordActual? p a).any fun x =>
      (ScalarInputs.wordActual? p b).any (· != x))

/-- Several branches can call a small helper with exactly the same incoming
    operands. Inlining it into an already selected worker exposes their common
    state. Charge every copy in every selected caller context. -/
private def forwarded (p : Checked) (outer : String) (worker : CheckedProc)
    (copies remaining : Nat) : Plan := Id.run do
  let sites := calls worker
  for s in sites do
    if s.callee == outer || s.callee == worker.decl.name || s.args.isEmpty ||
        !s.args.all (· < worker.decl.args.length) then continue
    let group := sites.filter fun t => t.callee == s.callee && t.args == s.args
    unless group.length ≥ 2 do continue
    let some leaf := boundedWorker p s.callee 32 | continue
    if copies * group.length * leaf.code.size ≤ remaining then
      return [(worker.decl.name, group.map (·.pc))]
  return []

/-- Pick one loop with differing literal arguments to the same private worker.
    Spend at most 320 checked instructions across the selected direct calls
    and one level of repeated forwarding; the backend retains its ordinary
    inlining choices everywhere else. -/
def plan (p : Checked) : Plan := Id.run do
  for caller in p.procs do
    let mut loops := []
    for pc in [:caller.code.size] do
      if let some head := backedge pc caller.code[pc]! then loops := (head,pc) :: loops
    if loops.isEmpty then continue
    let sites := calls caller
    -- Count once per callee. Five or more sites exceed the per-worker budget.
    let mut groups : Std.HashMap String (Array Site) := {}
    for s in sites do
      let prior := groups[s.callee]?.getD #[]
      if prior.size ≤ 4 then groups := groups.insert s.callee (prior.push s)
    for first in sites do
      let group := groups[first.callee]?.getD #[]
      unless 2 ≤ group.size && group.size ≤ 4 && group[0]?.any (·.pc == first.pc) do continue
      if first.callee == caller.decl.name then continue
      let selected := group.filter fun s => group.any (differ caller s)
      let some entry := selected[0]? | continue
      let some last := selected.back? | continue
      unless loops.any (fun (head,latch) => head ≤ entry.pc && last.pc ≤ latch) do continue
      let some worker := boundedWorker p first.callee 64 | continue
      let cost := selected.size * worker.code.size
      return (caller.decl.name, selected.toList.map (·.pc)) ::
        forwarded p caller.decl.name worker selected.size (320 - cost)
  return []

end Vive.Values.Native.ContextCalls
