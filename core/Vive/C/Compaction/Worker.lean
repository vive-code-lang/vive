-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Parser
import Vive.C.Objects.Worker

/-! Parse the whole private worker and execute its labels over the
declared C places. Copies leave the old descriptor or item in its
physical slot. Its next use is governed by the instruction stream. -/
namespace Vive.C.Compaction
open Scalar (Tokens Place Expr)

inductive Instruction where
  | transfer (b : Block)
  | jump (label : String)
  | ret (ok : Bool)
  deriving DecidableEq, Repr

abbrev Worker := Scalar.Worker Instruction Objects.Variable

private def instruction (ts : Tokens) : Option (Instruction × Tokens) := do
  match ts with
  | .name "return" :: .name "true" :: .symbol ";" :: tail => return (.ret true,tail)
  | .name "return" :: .name "false" :: .symbol ";" :: tail => return (.ret false,tail)
  | .name "goto" :: .name dst :: .symbol ";" :: tail => return (.jump dst,tail)
  | ts =>
    let (body,no,.name "goto" :: .name dst :: .symbol ";" :: tail) ← readTransfer ts | none
    return (.transfer ⟨body,dst,no⟩,tail)

def worker (source : String) : Option Worker :=
  Scalar.Parser.parseWorkerAs Objects.Parser.declarations instruction source

inductive Local (α : Type) where
  | cursor (c : Cursor α)
  | buffer (b : Buffer α)
  | item (x : α)
  | pointer (addr : Address α)
  | word (n : UInt64)

abbrev State (α : Type) := Place → Option (Local α)

def State.write (s : State α) (p : Place) (v : Local α) : State α :=
  fun q => if q = p then some v else s q

@[simp] theorem State.here (s : State α) : s.write p x p = some x := by simp [write]

@[simp] theorem State.away (s : State α) (apart : q ≠ p) : s.write p x q = s q := by simp [write,apart]

def position (s : State α) : Expr → Option Nat
  | .literal .u64 x => if 0 ≤ x ∧ x < 2^64 then some x.toNat else none
  | .load (.outer p) | .cast .u64 (.load (.outer p)) => do
    let .word n ← s p | none
    return n.toNat
  | _ => none

def State.cursor (s : State α) (p : Place) : Option (Cursor α) :=
  match s p with | some (.cursor c) => some c | _ => none

def Transfer.inputs (t : Transfer) (s : State α) : Option (NativeCall α) := do
  match t.move with
  | .start n =>
    let .buffer b ← s t.item | none
    return .start b (← position s n)
  | .stop _ => return .stop (← s.cursor t.cursor)
  | .next .. => return .next (← s.cursor t.cursor)
  | .nextBack .. => return .nextBack (← s.cursor t.cursor)
  | .keep .. =>
    let .item x ← s t.item | none
    return .keep (← s.cursor t.cursor) x
  | .last .. => return .last (← s.cursor t.cursor)

def Transfer.write (t : Transfer) (s : State α) : NativeReply α → State α
  | .refused => s
  | .opened c | .kept c => s.write t.cursor (.cursor c)
  | .closed b => s.write t.item (.buffer b)
  | .taken c x => (s.write t.cursor (.cursor c)).write t.item (.item x)
  | .borrowed p => s.write t.item (.pointer p)

def Block.apply (b : Block) (s : State α) : Option (String × State α) := do
  let (label,out) ← b.run (← b.inputs s)
  return (label,b.write s out)

def Worker.exec (w : Worker) : Nat → String → State α → Option (Bool × State α)
  | 0,_,_ => none
  | fuel+1,pc,s => do
    match ← w.fetch pc with
    | .transfer op =>
      let (dst,t) ← op.apply s
      exec w fuel dst t
    | .jump dst => exec w fuel dst s
    | .ret ok => return (ok,s)

theorem Worker.transfer {w : Worker} (hit : w.fetch pc = some (.transfer b))
    (step : b.apply s = some (dst,t)) : w.exec (fuel+1) pc s = w.exec fuel dst t := by
  simp [exec,hit,step]

theorem Worker.returned {w : Worker} (hit : w.fetch pc = some (.ret ok)) :
    w.exec (fuel+1) pc s = some (ok,s) := by simp [exec,hit]

end Vive.C.Compaction
