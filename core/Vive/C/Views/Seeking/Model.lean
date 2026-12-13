-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Seeking.Syntax
import Vive.C.Views.Search.Memchr
import Vive.C.Views.Worker.Variables

/-! Search a visible span first, then publish the last byte and
    the advanced cursor once. For the library variant the span
    consists of bytes distinct from the full-width search word. -/
namespace Vive.C.Views.Seeking
open Scalar (Place Expr Tokens)
open Lanes (Limit word number Window difference)

def sensor (place : Place) (x : UInt8) : Scalar.Lookup := fun key =>
  if key == .outer place then some (integerCell x.toUInt64) else none

def Query.permit (q : Query) (key : UInt64) (x : UInt8) := match q with
  | .needle => some (x.toUInt64 != key)
  | .while_ e => test (sensor (.name "byte") x) e

def Query.scan (q : Query) (key : UInt64) (d : Descriptor) (m : Heap) (i : UInt64) : Nat → Option Nat
  | 0 => some 0
  | n+1 => do
    let x ← d.load? m i
    if ← q.permit key x then return (← q.scan key d m (i+1) n)+1
    return 0

def Query.find (q : Query) (key : UInt64) (d : Descriptor) (m : Heap) (i : UInt64) (count : Nat) := match q with
  | .needle => Search.Fast.skip d m key i.toNat count
  | .while_ _ => q.scan key d m i count

def space (idx bound : UInt64) (d : Descriptor) := min bound.toNat d.len.toNat - idx.toNat

def Plan.commit (p : Plan) (vars : Vars) (s : Slots) (x : UInt8) (i : UInt64) : Option Slots := do
  let slots ← putWord vars s p.last x.toUInt64
  putWord vars slots p.cursor i

def Plan.capture (p : Plan) (vars : Vars) (s : Slots) (m : Heap) : Option (Nat × Slots) := do
  let d ← getView vars s p.view
  let i ← value (lookup vars s) (word p.cursor)
  let limit ← value (lookup vars s) p.limit.expr
  let key ← value (lookup vars s) p.key.expr
  let n ← p.query.find key d m i (space i limit d)
  match n with
  | 0 => return (0,s)
  | n+1 =>
    let x ← d.load? m (i+n.toUInt64)
    return (n+1,← p.commit vars s x (i+(n+1).toUInt64))

end Vive.C.Views.Seeking
