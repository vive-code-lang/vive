-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Reader
import Vive.Core.Native.WorkerSelection

/-! Read the proposed defaults at their original instruction positions
    in the graph prepared for native lowering. -/
namespace Vive.Compiler.Optimization.OwnerDefaults
open Core Native

structure Proposal where
  name : String
  pc : Nat
  ranges : Initialization.ZeroRanges

def proposals (l : Lowering) :=
  l.workerFrames.flatMap fun frame => frame.freshOwners.toList.map fun (pc,rs) =>
    Proposal.mk frame.proc.decl.name pc rs

def Proposal.inspect (g : Checked) (row : Proposal) : Result (List Segment) := do
  let some f := g.findProc? row.name | throw "missing allocation worker"
  let some (.step (.alloc owner (.lit words)) y _) := f.code[row.pc]? | throw "expected a fixed-size owner allocation"
  review g ⟨row.name,y,owner,[]⟩ words.toNat row.ranges

structure Issue where
  proposal : Proposal
  reason : String

def inspectAll (g : Checked) : List Proposal → Except Issue Unit
  | [] => .ok ()
  | row :: rest => match row.inspect g with
    | .error reason => .error ⟨row,reason⟩
    | .ok _ => inspectAll g rest

def certify (l : Lowering) : Except Issue Nat := do
  let rows := proposals l
  inspectAll l.graph rows
  return rows.length

end Vive.Compiler.Optimization.OwnerDefaults
