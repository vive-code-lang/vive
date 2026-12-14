-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Optimize.Loops.Policy

/-! Scalar instruction costs shared by loop scheduling and call specialization. -/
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

def Work.units (w : Work) (p : Prices := {}) : Nat :=
  w.arithmetic + p.load*w.loads + p.store*w.stores + p.branch*w.branches +
    p.call*w.calls + p.convert*w.conversions

/-- Work performed by original checked instructions when pricing a replacement
    of an entire region. Moves and jumps are free in the coalesced frame. -/
@[inline] private def Work.step (op : Op) (yes no : Nat) : Work :=
  let branch := if yes != no && op.canTakeFailure then 1 else 0
  match op with
  | .set .. | .move .. | .drop .. => {}
  | .load .. | .byteLoad .. | .octetLoad .. | .lookup .. => {loads := 1, branches := branch}
  | .store .. | .byteStore .. => {stores := 1, branches := branch}
  | .call .. => {calls := 1, branches := branch}
  | .cmp .. => {branches := branch}
  | .select .. => {arithmetic := 1}
  -- A packed reduction widens its lanes before combining them.
  | .bin (.lanes .sum _) .. | .bin (.lanes .dot _) .. => {conversions := 1, arithmetic := 1}
  | _ => {arithmetic := 1, branches := branch}

/-- Charge at least one instruction for each site in a code-size allowance. -/
def Work.issued : Instr → Nat
  | .step op yes no => max 1 (inline (step op yes no).units)
  | _ => 1

def Work.procedure (p : CheckedProc) : Nat :=
  p.code.foldl (fun n ins => n + issued ins) 0

@[inline] private def Work.accumulate (w : Work) : Instr → Work
  | .step op yes no => w + step op yes no
  | _ => w

def Work.region (p : CheckedProc) (sites : Array Nat) : Work :=
  sites.foldl (fun total pc => total.accumulate p.code[pc]!) {}

/-- Charge each site to its innermost region. The forest orders children
    before parents, and each header belongs directly to its own region. -/
def Work.regions (p : CheckedProc) (owners : Array Nat) (parents : Array (Option Nat)) : Array Work := Id.run do
  let mut work := Array.replicate parents.size ({} : Work)
  for h : pc in [:owners.size] do
    work := work.modify owners[pc] (·.accumulate p.code[pc]!)
  for h : i in [:parents.size] do
    if let some header := parents[i] then
      let inside := work[i]!
      work := work.modify owners[header]! (· + inside)
  return work

end Vive.Core.Loops
