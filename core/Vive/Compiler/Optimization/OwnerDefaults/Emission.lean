-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Statement.Render
import Vive.Compiler.Optimization.OwnerDefaults.Selection
import Vive.C.Owners.Allocation
import Vive.Core.Native.Instructions

/-! Check the literal allocation in its prepared graph, and read the
    ordinary instruction statement for each possible argument layout. -/
namespace Vive.Compiler.Optimization.OwnerDefaults
open Core Native C.Owners.Allocation
open Optimizer.Workers (WorkerVariant)

structure Request where
  dst : Nat
  words : UInt64
  yes : Nat
  no : Nat
  deriving DecidableEq

def Request.at? (q : CheckedProc) (pc : Nat) : Option Request :=
  match q.code[pc]? with
  | some (.step (.alloc dst (.lit words)) y n) => some ⟨dst,words,y,n⟩
  | _ => none

def Request.block (r : Request) (e : Emitter) (pc : Nat) := do
  let stmt ← (Instructions.emitOp e [] pc (.alloc r.dst (.lit r.words)) r.yes r.no .ordinary).toOption
  read (e.place r.dst) (e.bank r.dst) (C.Statement.renderLines [stmt])

def Request.Agrees (r : Request) (e : Emitter) (rs : Initialization.ZeroRanges) (b : Block) :=
  b.words = r.words.toNat ∧ b.banked = e.banked ∧ b.granted = C.label r.yes ∧ b.refused = C.label r.no ∧
    b.stores.map Store.range = rs

instance : Decidable (Request.Agrees r e rs b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def Request.valid (r : Request) (e : Emitter) (pc : Nat) (rs : Initialization.ZeroRanges) :=
  (r.block e pc).any fun b => decide (r.Agrees e rs b)

def rendered (e : Emitter) (pc : Nat) (rs : Initialization.ZeroRanges) :=
  match Request.at? e.proc pc with
  | none => false
  | some r =>
    let source := (e.graph.findProc? e.proc.decl.name).bind (Request.at? · pc)
    decide (source = some r) && r.valid e pc rs &&
      r.valid (variantFrame .checked e) pc rs

def problem (l : Lowering) := l.workerFrames.findSome? fun f =>
  (f.freshOwners.toList.find? fun (pc,ranges) => !rendered (l.emitter f) pc ranges).map fun (pc,ranges) =>
    Proposal.mk f.proc.decl.name pc ranges

def verify (l : Lowering) : Except Issue Nat := do
  let n ← certify l
  if let some row := problem l then throw ⟨row,"allocation statement does not match the reviewed defaults"⟩
  return n

end Vive.Compiler.Optimization.OwnerDefaults
