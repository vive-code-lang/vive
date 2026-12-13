-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.ASCII.Model
import Vive.Core.Reference.Library.Bytes.Order.PrefixLength

/-! Both scans advance only over a matching prefix. The group check
    differs, but the final search uses the first nonzero byte in a word. -/
namespace Vive.Core.Reference.Library.Bytes.Scan
open Order UTF8

inductive Mode where | ascii | common
  deriving DecidableEq

namespace Mode
abbrev Request : Mode → Type | .ascii => UTF8.Request | .common => Pair.Request
def length : (s : Mode) → s.Request → Nat | .ascii,r => r.len | .common,r => r.p.common
def stop : (s : Mode) → s.Request → Nat | .ascii,r => ASCII.stop r | .common,r => r.p.first
def policy : (s : Mode) → s.Request → RunPolicy | .ascii,r => r.policy | .common,r => r.policy
def memory : (s : Mode) → s.Request → Memory | .ascii,r => r.mem | .common,r => r.p.memory
def source : (s : Mode) → s.Request → Bool → ByteView
  | .ascii,r,_ => r.view
  | .common,r,b => if b then r.p.right else r.p.left
theorem limit (s : Mode) (r : s.Request) : s.stop r≤s.length r := by
  cases s
  · exact ASCII.limit r
  · exact r.p.bound
theorem covers (s : Mode) (r : s.Request) (b) : s.length r≤(s.source r b).length := by
  cases s
  · exact Nat.le_refl _
  · cases b <;> first | exact Nat.min_le_left .. | exact Nat.min_le_right ..
theorem width (s : Mode) (r : s.Request) (b) : (s.source r b).length<2^64 := by
  cases s
  · exact r.sized
  · cases b <;> first | exact r.sized.1 | exact r.sized.2
theorem sized (s : Mode) (r : s.Request) : s.length r<2^64 :=
  Nat.lt_of_le_of_lt (s.covers r false) (s.width r false)
end Mode

inductive Stage : Mode → Type
  | enter : Stage s
  | tiny : Stage s
  | probe : Stage .ascii
  | start : Stage .common
  | large : Stage s
  | medium : Stage s
  | tail : Stage s
  deriving DecidableEq

def Stage.pc : {s : Mode} → Stage s → Nat
  | _,.enter => 0 | _,.probe => 17 | _,.start => 4
  | .ascii,.tiny => 4 | .ascii,.large => 28 | .ascii,.medium => 37 | .ascii,.tail => 46
  | .common,.tiny => 7 | .common,.large => 22 | .common,.medium => 31 | .common,.tail => 40
def Stage.cost : Stage s → Nat | .enter => 5 | .start | .probe => 4 | .large => 3 | .medium => 2 | _ => 1
def Stage.words : Stage .ascii → Nat | .large => 32 | _ => 8
def Stage.size : {s : Mode} → Stage s → Nat | .ascii,h => 8*h.words | .common,.large => 512 | .common,_ => 32
def Stage.fits (h : Stage s) (n i : Nat) : Prop :=
  match h with
  | .enter | .start => i=0
  | .tiny => True
  | .probe => 64≤n ∧ i%8=0
  | _ => 8≤n

structure Point (h : Stage s) where
  r : s.Request
  i : Nat
  before : i≤s.stop r
  fits : h.fits (s.length r) i
  saved : Slots := #[]

variable {s : Mode} {h : Stage s}
theorem Point.le (x : Point h) : x.i≤s.length x.r := Nat.le_trans x.before (s.limit x.r)
theorem Point.sized (x : Point h) : x.i<2^64 := Nat.lt_of_le_of_lt x.le (s.sized x.r)
def Point.potential (x : Point h) := s.length x.r-x.i+h.cost
def Point.offset (x : Point h) (last : Bool) := if last then s.length x.r-8 else x.i
def Point.group : {s : Mode} → {h : Stage s} → Point h → UInt64
  | .ascii,h,x => ASCII.fold x.r x.i h.words
  | .common,h,x => if Guard.same (PrefixLength.group x.r.p x.i h.size) then 1 else 0

end Vive.Core.Reference.Library.Bytes.Scan
