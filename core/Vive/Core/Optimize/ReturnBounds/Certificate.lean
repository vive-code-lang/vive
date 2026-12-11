-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow.Solver
import Vive.Core.Optimize.CallIndex
import Vive.Core.Optimize.IndexedAccess
import Vive.Core.WrittenSlots

/-! Carry a callee's published index bounds through the caller's checked
    frame and validate the incoming facts at an indexed access. -/
namespace Vive.Core.ReturnBounds

abbrev Calls := String → Bool → Row

def Fact.stronger (f g : Fact) :=
  f.view == g.view && f.index == g.index && g.width ≤ f.width

def proves (row : Row) (f : Fact) := row.any (·.stronger f)

def Fact.map? (f : Fact) (args : List Nat) : Option Fact := do
  let view ← actual? args f.view
  let index ← actual? args f.index
  return ⟨view,index,f.width⟩

def retained (row : Row) (writes : List Nat) : Row :=
  row.filter fun f => !writes.contains f.view && !writes.contains f.index

def copy (row : Row) (dst src : Nat) : Row :=
  (row.filterMap fun f =>
    if f.index == src && f.view != dst then some {f with index := dst} else none) ++ retained row [dst]

def step (calls : Calls) (inputs : InputPlan) (row : Row) (op : Op) (ok : Bool) : Row :=
  match op with
  | .set d (.reg i) => copy row d i
  | .octetFind d v .. =>
    if ok && d != v then ⟨v,d,1⟩ :: retained row [d] else retained row [d]
  | .call name ts args ws =>
    let known := retained row (inputs.writes name args)
    -- Window refusal includes preflight. No exit promise holds on that
    -- path, and restored parent descriptors differ from window formals.
    let new := if ts.isEmpty && ws.isEmpty then (calls name ok).filterMap (·.map? args) else []
    new ++ known.filter (!proves new ·)
  | _ => (Range.writtenSlots ok op).elim [] (retained row)

def transfer (p : CheckedProc) (calls : Calls) (inputs : InputPlan) (pc : Nat) (row : Row) : List (Nat × Row) :=
  match p.code[pc]? with
  | some (.jump dst) => [(dst,row)]
  | some (.step op yes no) => [(yes,step calls inputs row op true),(no,step calls inputs row op false)]
  | _ => []

def covers (required provided : Row) := required.all (proves provided)

structure Certificate (p : CheckedProc) (calls : Calls) (inputs : InputPlan) where
  table : Array (Option Row)
  closed : Analysis.closedBy covers [] (transfer p calls inputs) table = true

def Certificate.atPC (c : Certificate p calls inputs) (pc : Nat) : Row :=
  c.table[pc]?.join.getD []

def Certificate.admits (c : Certificate p calls inputs) (pc : Nat) (a : Optimizer.Access) :=
  match a.index with
  | .reg i => proves (c.atPC pc) ⟨a.owner,i,a.width⟩
  | .lit _ => false

end Vive.Core.ReturnBounds
