-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Seeking.Syntax
import Vive.C.Views.Search.Memchr
import Vive.C.Views.Lanes.Model

/-! Search a visible span first, then publish the last byte and
    the advanced cursor once. For the library variant the span
    consists of bytes distinct from the full-width search word. -/
namespace Vive.C.Views.Seeking
open Lanes (word)

/-- The scalar lap has no reduction and returns to the search prelude. -/
abbrev Plan.lap (p : Plan) : Lanes.Plan :=
  ⟨⟨p.last,[],.add64,none⟩,⟨none,p.cursor,p.limit,p.view⟩,[],p.head,none⟩

/-- The first taken branch continues or breaks the C loop. Falling
    through its body executes the same increment as a continue. -/
private def passes (x : UInt8) : List (Scalar.Expr × Bool) → Option Bool
  | [] => some true
  | (e,pass)::rest => do
    if ← test (Lanes.sensor (.name "byte") x) e then some pass else passes x rest

def Query.permit (q : Query) (key : UInt64) (x : UInt8) := match q with
  | .needle => some (x.toUInt64 != key)
  | .repeated => some (x.toUInt64 == key)
  | .while_ ds => passes x ds
  | .masked bits value => some ((x.toBitVec &&& bits) == value)

def Query.scan (q : Query) (key : UInt64) (d : Descriptor) (m : Heap) (i : UInt64) : Nat → Option Nat
  | 0 => some 0
  | n+1 => do
    let x ← d.load? m i
    if ← q.permit key x then return (← q.scan key d m (i+1) n)+1
    return 0

def Masked.find (big : Bool) (bits val : BitVec 8) (key : UInt64) (d : Descriptor) (m : Heap) (i : UInt64)
    (count : Nat) : Option Nat := do
  if count = 0 then return 0
  let read := fun (j : Nat) => d.load? m (i+j.toUInt64)
  if ((← read 0).toBitVec &&& bits) != val then return 0
  if count ≥ 8 then
    if ((← read 1).toBitVec &&& bits) != val then return 1
  let n ← groups big bits val read 8 0 (count/64)
  let k ← groups big bits val read 1 n ((count-n)/8)
  ((Query.masked bits val).scan key d m (i+(n+k).toUInt64) (count-(n+k))).map (n+k+·)

def Query.find (q : Query) (key : UInt64) (d : Descriptor) (m : Heap) (i : UInt64) (count : Nat) := match q with
  | .needle => Search.Fast.skip d m key i.toNat count
  | .masked bits val => Masked.find false bits val key d m i count
  | _ => q.scan key d m i count

def space (idx bound : UInt64) (d : Descriptor) := min bound.toNat d.len.toNat - idx.toNat

/-- On exhaustion a direct search assigns the fitted endpoint.
    Partial matches and the other searches advance by the skipped count. -/
def Plan.advance (p : Plan) (i bound : UInt64) (d : Descriptor) (n : Nat) :=
  if p.exit?.isSome ∧ n = space i bound d then
    if bound ≤ d.len then bound else d.len
  else i+n.toUInt64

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
    return (n+1,← p.lap.commit vars s (p.advance i limit d (n+1)) x 0)

end Vive.C.Views.Seeking
