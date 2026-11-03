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

/-- Physical work affected by one alternative. The scalar tail runs the
    original operations. Recovery is paid only for groups that actually replay. -/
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
  deriving Inhabited, Repr

structure Quote where
  groupSaving : Int
  breakEven : Option Nat
  score : Int
  setup : Nat
  recovery : Nat
  growthBytes : Int
  deriving Inhabited, Repr

/-- Compare like units (1024ths of an issued operation per scalar iteration).
    For an unknown trip report the marginal saving and its break-even guard.
    An exact trip amortizes setup and charges the original scalar tail. -/
def Cost.quote (c : Cost) (p : Prices := {}) : Quote := Id.run do
  let width := max 1 c.lanes
  let entry := c.entry.units p
  let saving := (width * c.scalar.units p + c.scalarGroup.units p : Int) - c.grouped.units p
  let breakEven := if saving > 0 then some (width * (entry / saving.toNat + 1)) else none
  let score := match c.trips with
    | some 0 => 0
    | some n => ((n / width : Nat) * saving - entry - c.dispatch.units p) * 1024 / (n : Int)
    | none => saving * 1024 / (width : Int)
  return ⟨saving,breakEven,score,entry + c.dispatch.units p,c.recovery.units p,c.addedInstructions*p.instructionBytes⟩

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

def Work.region (p : CheckedProc) (sites : Array Nat) : Work :=
  sites.foldl (fun total pc => match p.code[pc]! with
    | .step op yes no => total + operation op (yes != no && op.canTakeFailure)
    | _ => total) {}

/-- Baseline issued operations of the complete scalar procedure. A checked
    load includes its refusal branch and a call includes the return transfer.
    This is the code-size allowance consumed by all disjoint alternatives. -/
def Work.procedure (p : CheckedProc) : Nat :=
  p.code.foldl (fun n ins => n + match ins with
    | .step op yes no => max 1 (operation op (yes != no && op.canTakeFailure)).units
    | _ => 1) 0

end Vive.Core.Loops
