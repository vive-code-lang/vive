-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Pricing

namespace Vive.Core.CallPlacement

/-- Reachable call sites in this export. A single-use worker can be inlined
    without duplicating its code. Recursion and multiple callers keep the
    downstream compiler's normal call and specialization choices. -/
def uses (graph : Checked) : Std.HashMap String Nat := Id.run do
  let mut result := {}
  for p in graph.procs do
    for ins in p.code do
      if let .step (.call name ..) .. := ins then
        result := result.insert name (result.getD name 0 + 1)
  return result

/-- Can the common success path finish without successful growth of this
    backing? Walk checked successors. A reserve refusal keeps its own edge. -/
private def bypasses (p : CheckedProc) (store : Nat) : Bool := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut pending := [0]
  while true do
    let pc :: rest := pending | break
    pending := rest
    if seen.contains pc then continue
    seen := seen.insert pc
    match p.code[pc]! with
    | .ret true => return true
    | .step (.reserve i _) _ no =>
      pending := if i == store then no :: pending else p.code[pc]!.successors ++ pending
    | ins => pending := ins.successors ++ pending
  return false

/-- A successful relocation-only worker can stay behind a cold call while
    its caller's frequent capacity test stays visible. A wrapper which itself
    contains the capacity bypass has a different cost. -/
def relocation (p : CheckedProc) : Bool := Id.run do
  let mut moved : List Nat := []
  let mut reserved : List Nat := []
  for ins in p.code do
    match ins with
    | .step (.copyWithin i ..) .. | .step (.smoveWithin i ..) .. => moved := i :: moved
    | .step (.smove src _ dst _) .. => if src == dst then moved := src :: moved
    | .step (.reserve i _) .. => reserved := i :: reserved
    | _ => pure ()
  return moved.eraseDups.any fun i => reserved.contains i &&
    (p.decl.args[i]?).any (fun s => s.live && (s.ty matches .slots _ | .buf _)) && !bypasses p i

structure Quote where
  /-- C ABI call, values spilled through result pointers, and loads on return. -/
  boundary : Loops.Work
  duplicated : Nat
  pressure : Nat
  derivesBenefit : Bool
  deriving Repr

/-- Address-taken results are observable across a worker call. Removing the
    only boundary can promote its scalar results. Branches proved by a closed
    calling context also release pressure. The source CFG bounds live state
    on a loop backedge; no timelike assumption about a trip count is needed. -/
def quote (p : CheckedProc) (calls scalarOutputs carried specialized : Nat) : Quote :=
  let boundary : Loops.Work := {calls := 1, stores := scalarOutputs, loads := scalarOutputs}
  let duplicated := (calls-1) * p.code.size
  let pressure := carried - specialized
  let benefit := scalarOutputs > 1 || specialized > 0
  ⟨boundary,duplicated,pressure,benefit && boundary.units > pressure + duplicated⟩

end Vive.Core.CallPlacement
