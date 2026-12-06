-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.CallPlacement

/-- An adapter between calling conventions. There is one call, with
    only scalar assignments and loan projections around it. The adapter
    can disappear into a wrapper without copying its callee there. -/
def forwardsFrame (p : CheckedProc) : Bool := Id.run do
  let mut called := false
  for ins in p.code do
    match ins with
    | .ret .. => pure ()
    | .step (.call ..) .. =>
      if called then return false
      called := true
    | .step op .. =>
      unless op matches .set .. | .move .. | .borrow .. | .endLoans .. | .clear .. do return false
    | _ => return false
  return called && p.decl.slots.all (fun s => s.ty.isScalar || s.ty.isLoan)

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

end Vive.Core.CallPlacement
