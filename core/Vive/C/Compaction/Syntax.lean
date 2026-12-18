-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Expressions
import Vive.C.Compaction.Steps

/-! A cursor block contains a possible refusal, a transfer and a success
jump. The element type and method of transfer come from the assignment. -/
namespace Vive.C.Compaction
open Scalar (Place Expr)

inductive Move where
  | start (first : Expr)
  | stop (exhausted : Bool)
  | next (type_ : String) (copy : Bool)
  | nextBack (type_ : String) (copy : Bool)
  | keep (type_ : String) (copy : Bool)
  | last (type_ : String)
  deriving DecidableEq, Repr

structure Transfer where
  move : Move
  cursor : Place
  item : Place
  deriving DecidableEq, Repr

structure Block extends Transfer where
  yes : String
  no : Option String
  deriving DecidableEq, Repr

private def field (p : Place) (name : String) := Expr.load (.outer (.field p name))

def Transfer.test (t : Transfer) : Expr :=
  let kept := field t.cursor "kept"
  let read := field t.cursor "read"
  let len := field (.field t.cursor "storage") "len"
  match t.move with
  | .start n => .binary .le n (field t.item "len")
  | .stop _ => .orElse (.binary .eq kept read) (.binary .eq read len)
  | .next .. | .nextBack .. => .binary .lt read len
  | .keep .. => .binary .lt kept read
  | .last .. => .binary .ne kept (.literal .int 0)

def Move.acceptsGuard : Move → Bool → Bool
  | .start index, guarded => guarded || index == .literal .u64 0
  | .stop exhausted, guarded => !exhausted == guarded
  | .next .., _ | .keep .., _ => true
  | _, guarded => guarded

def Move.accepts (m : Move) (inp : Call b c x) : Bool :=
  match m,inp with
  | .start ..,.start .. | .stop ..,.stop .. | .next ..,.next .. | .nextBack ..,.nextBack ..
  | .keep ..,.keep .. | .last ..,.last .. => true
  | _,_ => false

theorem Arguments.accepts {m : Move} (h : Arguments cap inp source) : m.accepts inp = m.accepts source := by
  cases h <;> cases m <;> rfl

def Block.run (b : Block) (inp : NativeCall α) : Option (String × NativeReply α) := do
  guard (b.move.accepts inp)
  let out ← inp.apply b.no.isNone
  if out.success then return (b.yes,out)
  let label ← b.no
  return (label,out)

end Vive.C.Compaction
