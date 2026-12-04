-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Boundary.Fields

/-! A split iterator owns a half-open interval and a
    remaining piece budget. The final capped piece contains
    the whole unvisited interval, including any delimiters. -/
namespace Vive.Core.Reference.Library.Collection

namespace Separator

abbrev Slice := Boundary.Slice
abbrev Window := Boundary.Window
abbrev word_ (n : Nat) := Value.word n.toUInt64
abbrev flag := Boundary.flag
structure Start where
  src : Slice
  limit : UInt64 := 0
structure Bounds extends Window where
  left : Nat
  reverse : Bool
  cap : Bool
  room : left<2^64
  valid : toWindow.valid
namespace Bounds
variable (s : Bounds)
abbrev len := s.high-s.low
def token := Value.record [word_ s.low,word_ s.high,word_ s.left,word_ (flag s.reverse),word_ (flag s.cap)]
def role := Value.record [s.token]
def point (d : Bool) := if d then s.high else s.low
def bound (d : Bool) := if d then s.low else s.high
def back (other : Bool) := s.reverse ^^ other
abbrev active := 0<s.left
abbrev last := s.left=1 ∧ s.cap=true
abbrev inside (i : Nat) := s.low≤i ∧ i<s.high
theorem covers : s.low≤s.high ∧ s.high≤s.source.data.size := s.valid
theorem fits : s.low<2^64 ∧ s.high<2^64 := by have := s.covers;have := s.source.fits;omega
def stop : Bounds := {s with low:=s.high,left:=0,room:=by decide,valid:=⟨Nat.le_refl _,s.valid.2⟩}
def drop (i : Nat) (h : s.inside i) (back : Bool) : Bounds :=
  let a := if back then s.low else i+1
  let b := if back then i else s.high
  let n := s.left-flag s.cap
  ⟨⟨s.source,a,b⟩,n,s.reverse,s.cap,Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.room,by
    have := s.covers; unfold inside at h
    change a≤b ∧ b≤s.source.data.size
    cases back <;> simp [a,b] <;> omega⟩
def piece (i : Nat) (back : Bool) : Window :=
  if back then {s.toWindow with low:=i+1} else {s.toWindow with high:=i}
end Bounds
def Start.bounds (s : Start) (rev cap : Bool) : Bounds :=
  ⟨s.src.all,if cap then s.limit.toNat else 1,rev,cap,by split <;> first | exact s.limit.toNat_lt | decide,⟨Nat.zero_le _,Nat.le_refl _⟩⟩
def begin_ (rev cap : Bool) (s : Start) :=
  let args := if cap then [word s.limit] else []
  s.src.call (args++[none]) (some (args++[some (s.bounds rev cap).role]))
structure Scan where
  bounds : Bounds
  pos : Nat
  back : Bool
  hit : Bool
  valid : bounds.low≤pos ∧ pos≤bounds.high
  matched : hit → pos<bounds.high
  active : bounds.active
structure Probe where
  bounds : Bounds
  index : Nat
  back : Bool
  valid : bounds.inside index
  active : bounds.active
structure Reply where
  probe : Probe
  answer : UInt64
namespace Probe
variable (p : Probe)
def role := Value.record [p.bounds.token,word_ p.index,word_ (flag p.back)]
def item := p.bounds.source.element p.index
def next (yes : Bool) : Scan :=
  ⟨p.bounds,if yes || p.back then p.index else p.index+1,p.back,yes,
    by have h:=p.valid;unfold Bounds.inside at h;split <;> omega,
    by intro hit;simp [hit];exact p.valid.2,p.active⟩
end Probe
namespace Scan
variable (s : Scan)
def role := Value.record [s.bounds.token,word_ s.pos,word_ (flag s.back),word_ (flag s.hit)]
def start (b : Bounds) (d : Bool) (v : b.active) : Scan :=
  let dir := b.back d
  ⟨b,b.point dir,dir,false,by have := b.covers;unfold Bounds.point;split <;> omega,fun h=>by contradiction,v⟩
abbrev stopped := s.hit=true ∨ s.bounds.last ∨ s.pos=s.bounds.bound s.back
abbrev live := ¬s.stopped
def pending := if s.back then s.pos-1 else s.pos
def probe (h : s.live) : Probe := ⟨s.bounds,s.pending,s.back,by
  have := s.valid
  unfold pending Bounds.inside
  have end_ : s.pos≠s.bounds.bound s.back := fun e=>h (.inr (.inr e))
  unfold Bounds.bound at end_
  split <;> simp_all <;> omega,s.active⟩
def out := if yes : s.hit then s.bounds.drop s.pos ⟨s.valid.1,s.matched yes⟩ s.back else s.bounds.stop
def piece := if s.hit then s.bounds.piece s.pos s.back else s.bounds.toWindow
def ask := s.bounds.source.call [s.role,none,none] <| if h : s.live then
  let p := s.probe h
  some [none,some p.role,some (.reference p.item)] else none
def finish := s.bounds.source.call [s.role,none,none] <| if s.stopped then some [none,some s.out.role,some s.piece.descriptor] else none
end Scan
def enter (d : Bool) (s : Bounds) :=
  s.source.call [s.role,none] (if h : s.active then some [none,some (Scan.start s d h).role] else none)
def Reply.spec (x : Reply) :=
  let r := x.probe
  r.bounds.source.call [r.role,Value.word x.answer,none] (some [none,word x.answer,some (r.next (x.answer != 0)).role])
end Separator

end Vive.Core.Reference.Library.Collection
