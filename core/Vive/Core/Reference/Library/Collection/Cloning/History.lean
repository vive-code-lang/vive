-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Position
import Vive.Core.Reference.Library.Collection.Cloning.Opening
import Vive.Core.Reference.Library.Collection.Compacting.History

/-! Successful acquisition enables a visit and put at each
    source index. A caller can recover the exact initialized
    prefix or resume at its first unvisited index. -/
namespace Vive.Core.Reference.Library.Collection

namespace Cloning

namespace Opening.Start
variable (s : Start) (e : Bool)
def progress (ys : List Value) :=
  {s.started e with pos:=ys.length.toUInt64,dest:=s.initial e++ys.toArray}
theorem zero : s.progress e []=s.started e := by simp [progress,started]
theorem token (ys : List Value) (x : Value) :
    ((s.progress e ys).given x).arrived.token=(s.progress e (ys++[x])).token := by
  simp [progress,Builder.token,Builder.vector,Builder.arrived,Builder.given,Array.append_push]
theorem capacity_ (grant : (s.grant e).ok) (ys : List Value) (h : ys.length<s.count) :
    (s.progress e ys).dest.size<(s.progress e ys).cap := by
  have := s.room e grant
  simp [progress,started];omega
theorem original (ys : List Value) (h : ys.length≤s.count) :
    (s.progress e ys).original=s.src.data[ys.length]? := by
  unfold Builder.original progress
  have fits : ys.length<2^64 := Nat.lt_of_le_of_lt h s.src.fits
  simp [started,UInt64.toNat_ofNat_of_lt' fits]
theorem active (ys : List Value) (h : ys.length<s.count) :
    (s.progress e ys).original=some s.src.data[ys.length] := by
  rw [original s e ys (Nat.le_of_lt h),getElem?_pos s.src.data ys.length h]
theorem closed (ys : List Value) (h : ys.length≤s.count) :
    ((s.progress e ys).close false).ok=decide (ys.length=s.count) := by
  have fits : ys.length<2^64 := Nat.lt_of_le_of_lt h s.src.fits
  have eq : (s.progress e ys).pos=(s.progress e ys).total ↔ ys.length=s.count := by
    change ys.length.toUInt64=s.count.toUInt64 ↔ _
    constructor
    · intro hh; have k := congrArg UInt64.toNat hh; simpa [UInt64.toNat_ofNat_of_lt' fits,UInt64.toNat_ofNat_of_lt' s.src.fits] using k
    · intro hh;rw [hh]
  unfold Builder.close
  by_cases done : ys.length=s.count
  · simp [eq.mpr done,done,Boundary.Slice.call]
  · have := mt eq.mp done; simp [this,done,Boundary.Slice.call]
end Opening.Start
namespace Transfer.Pair
variable (p : Pair)
open Compacting (Change)
def progress (ys : List Value) := {p.slot with scan:=p.slot.scan.final (ys.map Change.replace),pos:=ys.length.toUInt64}
theorem zero : p.progress []=p.slot := rfl
theorem size (v : p.valid) : p.slot.scan.unread.length=p.source.size := (p.dst.count false v.1).trans v.2
theorem next (ys : List Value) (h : ys.length≤p.source.size) :
    (p.progress ys).original=p.source[ys.length]? := by
  have b : ys.length<2^64 := Nat.lt_of_le_of_lt h p.small
  simp [Slot.original,progress,slot,UInt64.toNat_ofNat_of_lt' b]
theorem unread (ys : List Value) :
    (p.progress ys).scan.current=p.slot.scan.unread[ys.length]? := by
  simp [progress,Compacting.Scan.current,Compacting.Scan.remain]
private theorem more (s : Compacting.Scan) (cmds : List Change) (c : Change) :
    s.final (cmds++[c])=(s.final cmds).move c := by
  induction cmds generalizing s <;> simp_all [Compacting.Scan.final]
def put_ (p : Pair) (ys : List Value) (x : Value) := {(p.progress ys).drop with item:=x}
theorem token (v : p.valid) (ys : List Value) (h : ys.length<p.source.size) (x : Value) :
    (p.put_ ys x).inserted.token=(p.progress (ys++[x])).token := by
  have i : ys.length<p.slot.scan.unread.length := by rw [size p v]; exact h
  have hit := (p.unread ys).trans (getElem?_pos p.slot.scan.unread ys.length i)
  have scan : (p.progress (ys++[x])).scan=(p.progress ys).scan.drop.put x := by
    unfold progress
    simp only [List.map_append,List.map_cons,List.map_nil,more]
    change (p.progress ys).scan.move _=_
    rw [Compacting.Scan.move,hit];rfl
  unfold Slot.token
  rw [scan]
  simp [put_,Slot.inserted,Slot.drop,progress]
def result (ys : List Value) := Value.buffer p.dst.cap
  (p.slot.scan.kept ++ (ys ++ p.slot.scan.unread.drop ys.length) ++ p.slot.scan.suffix).toArray
theorem final (v : p.valid) (ys : List Value) (h : ys.length≤p.source.size) :
    (p.progress ys).scan.vector=p.result ys := by
  change (p.slot.scan.final _).vector=_
  rw [Compacting.Scan.finished,Compacting.replacements,size p v,List.take_of_length_le h]
  rfl
end Transfer.Pair
end Cloning

end Vive.Core.Reference.Library.Collection
