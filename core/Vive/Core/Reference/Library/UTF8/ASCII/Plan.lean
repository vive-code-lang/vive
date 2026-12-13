-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.ASCII.Fold
import Vive.Core.Reference.Library.Adapter.Formula.Reader

/-! The cursor never passes the first marked byte. Whole groups
    can only move forward. The last probe may revisit bytes
    already known to be ASCII. -/
namespace Vive.Core.Reference.Library.UTF8.ASCII
open Adapter

inductive Stage where | enter | tiny | probe | large | medium | tail
  deriving DecidableEq
def Stage.pc : Stage → Nat | .enter => 0 | .tiny => 4 | .probe => 17 | .large => 28 | .medium => 37 | .tail => 46
def Stage.cost : Stage → Nat | .enter => 5 | .probe => 4 | .large => 3 | .medium => 2 | _ => 1
def Stage.words : Stage → Nat | .large => 32 | _ => 8
def Stage.fits (h : Stage) (n i : Nat) : Prop :=
  match h with
  | .enter => i=0
  | .tiny => True
  | .probe => 64≤n ∧ i%8=0
  | _ => 8≤n

structure Point (h : Stage) where
  r : Request
  i : Nat
  prefix_ : i≤stop r
  fits : h.fits r.len i
  saved : Slots := #[]
theorem Point.le (x : Point h) : x.i≤x.r.len := Nat.le_trans x.prefix_ (limit x.r)
theorem Point.sized (x : Point h) : x.i<2^64 := Nat.lt_of_le_of_lt x.le x.r.sized
def Point.potential (x : Point h) := x.r.len-x.i+h.cost
def Point.offset (x : Point h) (last : Bool) := if last then x.r.len-8 else x.i

inductive Mark where | len | pos | byte | probe (last : Bool) | block
  deriving DecidableEq
abbrev Term := Formula Mark
abbrev Test := Formula.Test Mark
abbrev Tree := Formula.Tree Mark
def fields (x : Point h) : Mark → UInt64
  | .len => x.r.len.toUInt64
  | .pos => x.i.toUInt64
  | .byte => (x.r.data x.i).toUInt64
  | .probe b => wordAt x.r (x.offset b)
  | .block => fold x.r x.i h.words
def val (x : Point h) (t : Term) := t.eval (fields x)
def truth (x : Point h) (t : Test) := t.run (fields x)
def read (x : Point h) (t : Tree α) := t.eval (truth x)
def len : Term := .var .len
def pos : Term := .var .pos
def offset (last : Bool) : Term := if last then len-8 else pos
def mask (m : Mark) : Term := Formula.var m &&& .lit Bytes.Lanes.high
def active : Test := ⟨.lt,pos,len⟩
def first64 : Test := ⟨.lt,pos,64⟩
def front : Test := ⟨.lt,pos,len-8⟩
def groupSize (h : Stage) : Term := .lit (8*h.words).toUInt64
def room (h : Stage) : Test := ⟨.le,groupSize h,len-pos⟩

inductive Jump where
  | done (answer : Term)
  | next (stage : Stage) (cursor : Term)
def done (t : Term) : Tree Jump := .leaf (.done t)
def more (h : Stage) (t : Term) : Tree Jump := .leaf (.next h t)
def probe (h : Stage) (last : Bool) : Tree Jump :=
  let at_ := offset last
  let high := mask (.probe last)
  .branch ⟨.eq,high,0⟩ (more h (at_+8)) (done (at_+((Formula.zeros .low high) >>> 3)))
def block (h next : Stage) : Tree Jump :=
  let finish := more next pos
  .branch (room h) (.branch ⟨.eq,mask .block,0⟩ (more h (pos+groupSize h)) finish) finish
def tree : Stage → Tree Jump
  | .enter => .branch ⟨.lt,len,8⟩ (more .tiny 0) (.branch ⟨.le,64,len⟩ (more .probe 0) (more .large 0))
  | .tiny => .branch active (.branch ⟨.le,128,.var .byte⟩ (done pos) (more .tiny (pos+1))) (done len)
  | .probe => .branch first64 (probe .probe false) (more .large pos)
  | .large => block .large .medium
  | .medium => block .medium .tail
  | .tail => .branch active (.branch front (probe .tail false) (probe .tail true)) (done len)

def valid (x : Point h) : Jump → Prop
  | .done t => val x t = (stop x.r).toUInt64
  | .next k t => let i := (val x t).toNat
    k≠.enter ∧ i≤stop x.r ∧ k.fits x.r.len i ∧ x.r.len-i+k.cost<x.potential

@[simp] theorem branch (x : Point h) (t) (a b : Tree R) :
    read x (.branch t a b) = if truth x t then read x a else read x b := rfl
theorem lt (x : Point h) (a b : Term) : truth x ⟨.lt,a,b⟩ ↔ (val x a).toNat < (val x b).toNat := by
  change decide (val x a < val x b) = true ↔ _; simp only [decide_eq_true_eq,UInt64.lt_iff_toNat_lt]
theorem le (x : Point h) (a b : Term) : truth x ⟨.le,a,b⟩ ↔ (val x a).toNat ≤ (val x b).toNat := by
  change decide (val x a ≤ val x b) = true ↔ _; simp only [decide_eq_true_eq,UInt64.le_iff_toNat_le]
theorem length (x : Point h) : (val x len).toNat = x.r.len := UInt64.toNat_ofNat_of_lt' x.r.sized
theorem cursor (x : Point h) : (val x pos).toNat = x.i := UInt64.toNat_ofNat_of_lt' x.sized
theorem address (x : Point h) (wide : 8≤x.r.len) : (val x (offset b)).toNat = x.offset b := by
  cases b
  · exact cursor x
  · change (val x len-8).toNat = x.r.len-8
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [length]; exact wide)),length]; rfl

theorem active_ (x : Point h) : truth x active ↔ x.i<x.r.len := by rw [active,lt,cursor,length]
theorem ahead (x : Point h) : truth x first64 ↔ x.i<64 := by rw [first64,lt,cursor]; rfl
theorem front_ (x : Point h) (wide : 8≤x.r.len) : truth x front ↔ x.i<x.r.len-8 := by
  rw [front,lt,cursor]
  change x.i<(val x (offset true)).toNat ↔ _
  rw [address x wide]; rfl
theorem groupBytes (x : Point h) : (val x (groupSize h)).toNat = 8*h.words := by cases h <;> rfl
theorem fits (x : Point h) : truth x (room h) ↔ x.i+8*h.words≤x.r.len := by
  rw [room,le,groupBytes]
  change 8*h.words ≤ (val x len-val x pos).toNat ↔ _
  have ok : val x pos ≤ val x len := UInt64.le_iff_toNat_le.mpr (by rw [length,cursor]; exact x.le)
  rw [UInt64.toNat_sub_of_le _ _ ok,length,cursor]
  have := x.le
  omega

end Vive.Core.Reference.Library.UTF8.ASCII
