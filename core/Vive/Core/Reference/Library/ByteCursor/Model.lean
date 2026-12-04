-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Model
import Vive.Core.Reference.Library.Adapter.Cases

/-! An anchored cursor remembers two positions. Its extent is in
    bytes or bits according to the unit selected at construction.
    Reads move an endpoint only when the entire window is available. -/
namespace Vive.Core.Reference.Library.ByteCursor

structure Interval where
  first : UInt64
  stop : UInt64
  deriving DecidableEq
namespace Interval
def slot (r : Interval) : Option Value := some (.record [.word r.first,.word r.stop])
def count (r : Interval) := r.stop - r.first
def ordered (r : Interval) := r.first.toNat ≤ r.stop.toNat
def inside (r : Interval) (n : Nat) := r.ordered ∧ r.stop.toNat≤n
def encloses (r s : Interval) := r.first≤s.first ∧ s.stop≤r.stop
def room (r : Interval) (width : UInt64) := width≤r.count
def pos (r : Interval) (back : Bool) (n : UInt64) := if back then r.stop-n else r.first
def advance (r : Interval) (back : Bool) (n : UInt64) :=
  if back then {r with stop:=r.stop-n} else {r with first:=r.first+n}
instance (r : Interval) (n) : Decidable (r.inside n) := by unfold inside ordered; infer_instance
instance (r : Interval) (n) : Decidable (r.room n) := by unfold room; infer_instance
instance (r s : Interval) : Decidable (r.encloses s) := by unfold encloses; infer_instance
end Interval
def scale (bit : Bool) (n : Nat) := if bit then n*8 else n
structure State where
  view : ByteView
  sized : Bytes.sized view
  range : Interval
  mem : Memory
  policy : RunPolicy
structure Request extends State where width : UInt64
structure Trial extends State where part : Interval
def State.valid (s : State) (bit := false) :=
  let n := scale bit s.view.length
  n < UInt64.size ∧ s.range.inside n
instance (s : State) (b) : Decidable (s.valid b) := by unfold State.valid; infer_instance
def State.call (s : State) (args : Slots) (ok : Bool) (out : Slots) : Adapter.Call := ⟨args,s.mem,s.policy,0,ok,out,s.mem⟩
def State.frame (s : State) (out : Option Value) := #[Bytes.view s.view,s.range.slot,out]
def State.fields (s : State) (out : Option Value) := #[Bytes.view s.view,word s.range.first,word s.range.stop,out]
def initial (bit : Bool) (s : State) :=
  let ok := decide (s.valid bit)
  s.call (s.fields none) ok (s.fields (if ok then s.range.slot else none))
def count (s : State) := s.call (s.frame none) true (s.frame (word s.range.count))
def fork (s : State) := s.call (s.frame none) true (s.frame s.range.slot)
def commit (s : Trial) :=
  let ok := decide (s.range.encloses s.part)
  let slots := s.toState.frame s.part.slot
  s.toState.call slots ok (if ok then #[Bytes.view s.view,s.part.slot,none] else slots)
namespace Request
def pos (s : Request) (back : Bool) := s.range.pos back s.width
def rest (s : Request) (back move : Bool) := if move then s.range.advance back s.width else s.range
def piece (s : Request) (back : Bool) :=
  if s.range.room s.width then s.view.window (s.pos back).toNat s.width.toNat else none
def args (s : Request) (back move : Bool) := #[Bytes.view s.view,(s.rest back move).slot,word s.width]
def fields (s : Request) (back move : Bool) (value : Option Value) :=
  #[Bytes.view s.view,(s.rest back move).slot,word s.width,value]
end Request
def consume (back : Bool) (s : Request) :=
  let ok := decide (s.range.room s.width)
  s.toState.call (s.args back false) ok (s.args back ok)
def bytes (back move : Bool) (s : Request) :=
  let out := s.piece back
  s.toState.call (s.fields back false none) out.isSome (s.fields back (move && out.isSome) (out.map Value.byteView))

end Vive.Core.Reference.Library.ByteCursor
