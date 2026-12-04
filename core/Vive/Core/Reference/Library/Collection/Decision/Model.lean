-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Boundary.Model
import Vive.Core.Reference.Library.Collection.Laws.Iterator
import Vive.Core.Reference.Library.Collection.Delegate

/-! Binary search considers a half-open interval inside
    the shared slice. Its final reply distinguishes a
    matching index from the position for an insertion. -/
namespace Vive.Core.Reference.Library.Collection

namespace Decision

abbrev Slice := Boundary.Slice
structure Scan where
  src : Slice
  base : Nat
  len : Nat
  hit : Bool
  valid : base+len≤src.data.size
abbrev bit (x : Bool) : Nat := if x then 1 else 0
abbrev val (n : Nat) := Value.word n.toUInt64
def role (a b c : Nat) := Value.record [val a,val b,val c]
namespace Scan
variable (s : Scan)
def start (src : Slice) : Scan := ⟨src,0,src.data.size,false,by omega⟩
def token := role s.base s.len (bit s.hit)
abbrev half := s.len/2
abbrev mid := s.base+s.half
def remaining := if s.half=0 then 0 else s.len-s.half
def pending := role s.base s.mid s.remaining
abbrev active := 0<s.len
theorem inside (h : s.active) : s.mid<s.src.data.size := by
  have := s.valid;unfold mid half active at *;omega
theorem fit : s.len<2^64 ∧ s.base<2^64 ∧ s.mid<2^64 ∧ s.remaining<2^64 := by
  have := s.valid; have := s.src.fits; unfold mid remaining half;split <;> omega
def where_ (order : Nat) :=
  if s.remaining=0 then (if order=0 then s.base+1 else s.base) else (if order<2 then s.mid else s.base)
def matched (order : Nat) := decide (s.remaining=0 ∧ order=1)
def after (order : Nat) (h : s.active) : Scan :=
  ⟨s.src,s.where_ order,s.remaining,s.matched order,by
    have := s.valid
    unfold where_ remaining mid half active at *
    repeat' split
    all_goals omega⟩
theorem smaller (h : s.active) : s.remaining<s.len := by unfold remaining half active at *;split <;> omega
def query := s.src.element s.mid
theorem present (h : s.active) : s.src.data[s.mid]?=some s.query := by
  unfold query Boundary.Slice.element;rw [getElem?_pos s.src.data s.mid (s.inside h)];rfl
def opened (src : Slice) := src.call [none] (some [some (start src).token])
def probe := s.src.call [s.token,none,none] <| if s.active then some [none,some s.pending,some (.reference s.query)] else none
def result := s.src.call [s.token,none,none] <| if s.len=0 then some [none,some (val s.base),some (val (bit s.hit))] else none
end Scan
structure Reply where
  scan : Scan
  valid : scan.active
  word : UInt64
namespace Reply
variable (r : Reply)
def order (part : Bool) := if part then (if r.word.toNat=0 then 2 else 0) else r.word.toNat
def after (part : Bool) := r.scan.after (r.order part) r.valid
def before := r.scan.pending
def spec (part : Bool) := r.scan.src.call [r.before,Value.word r.word,none] <| if r.order part≤2 then some [none,some (.word r.word),some (r.after part).token] else none
end Reply
def answered (part : Bool) (r : Reply) := r.spec part
end Decision

end Vive.Core.Reference.Library.Collection
