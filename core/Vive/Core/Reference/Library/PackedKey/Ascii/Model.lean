-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Ascii.Marker
import Vive.Core.Reference.Library.Bytes.ASCII

/-! ASCII scanning stops at the limit even if the last packet
    contains a high byte outside the requested interval. -/
namespace Vive.Core.Reference.Library.PackedKey.Ascii
open Bytes.Lanes

structure Input extends Element.Input where
  limit : UInt64
namespace Input
variable (x : Input)
def lo := x.i.toNat
def hi := x.limit.toNat
def valid := x.lo≤x.hi ∧ x.hi≤x.k.size.toNat
instance : Decidable x.valid := inferInstanceAs (Decidable (_≤_ ∧ _≤_))
def answer := Bytes.ASCII.seek x.k.octet x.lo (x.hi-x.lo)
def first := x.lo/8
def end_ := extent x.hi
def skip (s : Nat) := if s=x.first then x.lo%8 else 0
def packet (s : Nat) := x.k.data.cells[s]!
def bits (s : Nat) := marks (x.packet s) (x.skip s)
def plain (i : Nat) := ∀ j,x.lo≤j → j<i → (x.k.octet j).toNat<128
def args (v : Option Value) := #[some (ContentKey.view x.k),word x.i,word x.limit,v]
def spec : Adapter.Call :=
  ⟨x.args none,x.mem,x.policy,x.end_-x.first,decide x.valid,x.args (if x.valid then word x.answer.toUInt64 else none),x.mem⟩

theorem selected (h : x.valid) :
    x.lo≤x.answer ∧ x.answer≤x.hi ∧ x.plain x.answer ∧ (x.answer<x.hi → 128≤(x.k.octet x.answer).toNat) := by
  have f := Bytes.ASCII.found x.k.octet x.lo (x.hi-x.lo)
  rw [show x.lo+(x.hi-x.lo)=x.hi by have:=h.1;omega] at f
  exact f

private theorem unique (h : x.valid) (lo_ : x.lo≤n) (hi_ : n≤x.hi) (clean : x.plain n)
    (last : n<x.hi → 128≤(x.k.octet n).toNat) : x.answer=n := by
  obtain ⟨a,b,before,hit_⟩ := x.selected h
  by_cases early : x.answer<n
  · have:=clean _ a early;have:=hit_ (by omega);omega
  by_cases late : n<x.answer
  · have:=before _ lo_ late;have:=last (by omega);omega
  omega

theorem finish (h : x.valid) (seen : x.plain (8*x.end_)) : x.answer=x.hi :=
  x.unique h h.1 (Nat.le_refl _) (fun j lo hi => seen j lo (by unfold end_ extent;omega)) (by omega)

theorem offset (s : Nat) : x.skip s<8 := by unfold skip;split<;>omega
theorem begins (le : x.first≤s) : x.lo≤8*s+x.skip s := by
  unfold skip first at *;split <;> omega
theorem read (lt : i<8) : x.k.octet (8*s+i)=bytes (x.packet s) i := by
  rw [Key.octet,show (8*s+i)/8=s by omega,show (8*s+i)%8=i by omega];rfl

private theorem extend (seen : x.plain (8*s)) (size : n≤8)
    (low : ∀ j,x.skip s≤j → j<n → (bytes (x.packet s) j).toNat<128) :
    x.plain (8*s+n) := by
  intro j lo lt
  by_cases earlier : j<8*s
  · exact seen _ lo earlier
  have at_ : x.skip s ≤ j-8*s := by unfold skip first;split<;>omega
  rw [show j=8*s+(j-8*s) by omega,x.read (by omega)]
  exact low _ at_ (by omega)

theorem clean (seen : x.plain (8*s)) (clear : ∀ j<8,mark (bytes (x.bits s) j)=false) :
    x.plain (8*(s+1)) := by
  rw [show 8*(s+1)=8*s+8 by omega]
  apply x.extend seen (Nat.le_refl _)
  intro j ge lt
  apply Nat.lt_of_not_ge;intro hi
  have yes := (flagMatch (x.packet s) lt (x.offset s)).mpr ⟨ge,hi⟩
  change mark (bytes (x.bits s) j)=true at yes
  rw [clear j lt] at yes;contradiction

def candidate (s : Nat) := 8*s+where_ (x.bits s)
theorem stopped (h : x.valid) (le : x.first≤s) (seen : x.plain (8*s)) (nz : x.bits s≠0) :
    x.answer=min x.hi (x.candidate s) := by
  obtain ⟨lt,ge,one,before⟩ := hit _ (x.offset s) nz
  have start := x.begins le
  have at_ : x.lo≤x.candidate s := by unfold candidate bits;omega
  have clean := x.extend seen (Nat.le_of_lt lt) before
  change x.plain (x.candidate s) at clean
  apply x.unique h (by have:=h.1;omega) (by omega) (fun i lo hi=>clean i lo (by omega))
  intro inside
  rw [Nat.min_eq_right (by omega),candidate,bits,x.read (s:=s) lt]
  exact one
end Input
end Vive.Core.Reference.Library.PackedKey.Ascii
