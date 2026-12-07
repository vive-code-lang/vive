-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.Loops

/-- Costs compare the changed operations. Work common to both versions cancels.
    Counts are independent of the compiler/ISA that will lower the plan. -/
structure Work where
  arithmetic : Nat := 0
  loads : Nat := 0
  stores : Nat := 0
  branches : Nat := 0
  calls : Nat := 0
  conversions : Nat := 0
  deriving Inhabited, Repr

def Work.plus (a b : Work) : Work :=
  ⟨a.arithmetic+b.arithmetic,a.loads+b.loads,a.stores+b.stores,
   a.branches+b.branches,a.calls+b.calls,a.conversions+b.conversions⟩

instance : Add Work := ⟨Work.plus⟩

def Work.times (w : Work) (n : Nat) : Work :=
  ⟨w.arithmetic*n,w.loads*n,w.stores*n,w.branches*n,w.calls*n,w.conversions*n⟩

/-- The portable estimate counts issued operations. Calls include the transfer
    and return at the ABI boundary. A backend can supply its measured prices. -/
structure Prices where
  load : Nat := 1
  store : Nat := 1
  branch : Nat := 1
  call : Nat := 2
  convert : Nat := 1
  instructionBytes : Nat := 4
  deriving Inhabited, Repr

def Work.units (w : Work) (p : Prices := {}) : Nat :=
  w.arithmetic + p.load*w.loads + p.store*w.stores + p.branch*w.branches +
    p.call*w.calls + p.convert*w.conversions

/-- How a schedule processes a nonempty partial group. -/
inductive TailWork where
  | original
  | fixed (work : Work)
  | perLap (work : Work)
  deriving Inhabited, Repr

/-- Physical work affected by one alternative. The scalar tail runs the
    original operations by default. Recovery is paid only for groups that actually replay. -/
structure Cost where
  scalar : Work
  grouped : Work := {}
  entry : Work := {}
  recovery : Work := {}
  lanes : Nat := 1
  trips : Option Nat := none
  addedInstructions : Int := 0
  /-- Work shared across the original group, such as distinct cache-line transfers. -/
  scalarGroup : Work := {}
  /-- Dispatch already paid when testing the trip guard. -/
  dispatch : Work := {}
  expandedInstructions : Nat := 0
  constantBytes : Nat := 0
  tailWork : TailWork := .original
  deriving Inhabited, Repr

/-- Counts from the same target and concrete offer. Scalar steps include
    tails and bypassed entries. Replay steps count the observed scalar prefix
    of a rejected group, including the first refusal. -/
structure History where
  entries : Nat
  attempts : Nat
  committedGroups : Nat
  rejectedGroups : Nat
  replaySteps : Nat
  scalarSteps : Nat
  deriving Inhabited, Repr

structure Quote where
  groupSaving : Int
  breakEven : Option Nat
  score : Int
  setup : Nat
  recovery : Nat
  growthBytes : Int
  observedWork : Option (Nat × Nat) := none
  deriving Inhabited, Repr

/-- Compare like units (1024ths of an issued operation per scalar iteration).
    For an unknown trip report the marginal saving and its break-even guard.
    An exact trip amortizes setup and charges the selected tail. -/
def Cost.quote (c : Cost) (p : Prices := {}) : Quote := Id.run do
  let width := max 1 c.lanes
  let entry := c.entry.units p
  let scalar := c.scalar.units p
  let saving := (width * scalar + c.scalarGroup.units p : Int) - c.grouped.units p
  let setup := entry + c.dispatch.units p
  let gain := saving.toNat
  let breakEven := if gain == 0 then none else some <| match c.tailWork with
    | .original => width * (setup / gain + 1)
    | .fixed tail =>
      -- Bound the tail cost and any loss of shared group credit.
      let lost := c.scalarGroup.units p - c.grouped.units p
      width * (setup + tail.units p + lost) / gain + 1
    | .perLap step =>
      let lap := step.units p
      if lap < scalar then
        -- Full groups pay down setup. Individual laps can cover its
        -- remainder before the next group is complete.
        width * (setup / gain) + min width (setup % gain / (scalar - lap) + 1)
      else
        width * ((setup + (width - 1) * (lap - scalar)) / gain + 1)
  let score := match c.trips with
    | some 0 => 0
    | some n =>
      let r := n % width
      let tail : Int := match c.tailWork with
        | .original => 0
        | .fixed work => if r == 0 then 0 else (r * scalar : Int) - work.units p
        | .perLap step => (r : Int) * ((scalar : Int) - step.units p)
      ((n / width : Nat) * saving + tail - setup) * 1024 / (n : Int)
    | none => saving * 1024 / (width : Int)
  return ⟨saving,breakEven,score,entry + c.dispatch.units p,c.recovery.units p,c.addedInstructions*p.instructionBytes + c.constantBytes,none⟩

/-- Charge scalar work on the paths that actually ran. Common tail work
    cancels in the score. A failed group pays its speculation and actual
    scalar replay. The entry predicate is charged on both outcomes. -/
def Cost.quoteHistory (c : Cost) (p : Prices) (h : History) : Quote := Id.run do
  let q := c.quote p
  let width := max 1 c.lanes
  let unit := c.scalar.units p
  let scalar := (width * unit + c.scalarGroup.units p) * h.committedGroups +
    (h.scalarSteps + h.replaySteps) * unit
  let replay := if q.recovery == 0 then h.replaySteps * unit else
    (h.replaySteps * q.recovery + width - 1) / width
  let planned := h.entries * c.dispatch.units p + h.attempts * c.entry.units p +
    (h.committedGroups + h.rejectedGroups) * c.grouped.units p + replay + h.scalarSteps * unit
  let steps := max 1 (h.committedGroups * width + h.scalarSteps + h.replaySteps)
  return {q with
    score := ((scalar : Int) - planned) * 1024 / (steps : Int)
    observedWork := some (scalar,planned)}

/-- Work performed by original checked instructions when pricing a replacement
    of an entire region. Moves and jumps are free in the coalesced frame. -/
def Work.operation (op : Op) (fallible : Bool) : Work :=
  let branch : Nat := if fallible then 1 else 0
  match op with
  | .set .. | .move .. | .drop .. => {}
  | .load .. | .byteLoad .. | .octetLoad .. | .lookup .. => {loads := 1, branches := branch}
  | .store .. | .byteStore .. => {stores := 1, branches := branch}
  | .call .. => {calls := 1, branches := branch}
  | .cmp .. => {branches := branch}
  | .select .. => {arithmetic := 1}
  | .scalar .. => {arithmetic := 1, branches := branch}
  | _ => {arithmetic := 1, branches := branch}

private def Work.atPC (p : CheckedProc) (pc : Nat) : Work := match p.code[pc]! with
  | .step op yes no => operation op (yes != no && op.canTakeFailure)
  | _ => {}

def Work.region (p : CheckedProc) (sites : Array Nat) : Work :=
  sites.foldl (fun total pc => total + atPC p pc) {}

/-- A site contributes once to the directly owning region. Its accumulated
    work then contributes once to the enclosing region. -/
def Work.regions (p : CheckedProc) (owners : Array Nat) (headers : Array (Nat × Option Nat)) : Array Work := Id.run do
  let ids := Std.HashMap.ofList (headers.toList.zipIdx.map fun ((header,_),i) => (header,i))
  let mut work := Array.replicate headers.size {}
  for (i,pc) in owners.toList.zipIdx do work := work.modify i (· + atPC p pc)
  for (row,i) in headers.toList.zipIdx do
    if let some parent := row.2.bind (ids[·]?) then
      let inside := work[i]!
      work := work.modify parent (· + inside)
  return work

/-- Baseline issued operations of the complete scalar procedure. A checked
    load includes its refusal branch and a call includes the return transfer.
    This is the code-size allowance consumed by all disjoint alternatives. -/
def Work.procedure (p : CheckedProc) : Nat :=
  p.code.foldl (fun n ins => n + match ins with
    | .step op yes no => max 1 (operation op (yes != no && op.canTakeFailure)).units
    | _ => 1) 0

end Vive.Core.Loops
