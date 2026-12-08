-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.CallPlacement

private def afterJumps? (p : CheckedProc) (pc : Nat) : Option Instr :=
  (p.followJumps? pc).bind fun i => p.code[i]?

/-- Both continuations return the status of the call, following unconditional jumps. -/
def propagates (p : CheckedProc) (yes no : Nat) : Bool :=
  (afterJumps? p yes matches some (.ret true)) && (afterJumps? p no matches some (.ret false))

/-- A single call after any jumps at entry. Both exits forward their status. -/
def directForwardTarget? (p : CheckedProc) : Option String := do
  let .step (.call target ..) yes no ← afterJumps? p 0 | none
  guard (propagates p yes no)
  return target

/-- An adapter passes its frame to one callee. A resident editor can also
    split a record, lend a place and restore it on either exit. -/
def forwardTarget? (p : CheckedProc) (resident := false) : Option String := Id.run do
  let mut target := none
  for ins in p.code do
    match ins with
    | .step (.call name ..) .. =>
      if target.isSome then return none
      target := some name
    | .ret .. | .step (.set ..) .. | .step (.move ..) .. | .step (.borrow ..) ..
    | .step (.endLoans ..) .. | .step (.clear ..) .. => pure ()
    | .jump .. | .step (.pack ..) .. | .step (.unpack ..) ..
    | .step (.object (.lend ..)) .. | .step (.object (.restore ..)) .. =>
      unless resident do return none
    | _ => return none
  return target

def forwardsFrame (p : CheckedProc) : Bool :=
  (forwardTarget? p).isSome && p.decl.slots.all (fun s => s.ty.isScalar || s.ty.isLoan)

def reachesSuccess (p : CheckedProc) (edges : Instr → List Nat) : Bool := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut pending := [0]
  while true do
    let pc :: rest := pending | break
    pending := rest
    if seen.contains pc then continue
    seen := seen.insert pc
    let ins := p.code[pc]!
    if ins matches .ret true then return true
    pending := edges ins ++ pending
  return false

/-- Can the common success path finish without successful growth of this
    backing? A reserve refusal keeps its own edge. -/
private def bypasses (p : CheckedProc) (store : Nat) : Bool :=
  reachesSuccess p fun ins => match ins with
    | .step (.reserve i _) _ no => if i == store then [no] else ins.successors
    | _ => ins.successors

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
