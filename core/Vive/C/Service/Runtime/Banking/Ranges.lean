-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Banking.History

/-!
# Contiguous and disjoint issued identity ranges

The first base of every positive reservation equals the prior
atomic counter. When the cumulative width fits below wraparound,
the natural intervals are ordered and pairwise disjoint. A second
claim of an installed pair consumes zero width.
-/
namespace Vive.C.Service.Runtime.Banking

theorem Issued.counter (hit : Issued .standard s e t) :
    t.next = s.next + e.count.toUInt64 ∧ (e.count ≠ 0 → e.first = s.next) := by
  cases e with
  | reserve =>
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨rfl,fun _ => rfl⟩
  | reply =>
    obtain ⟨_,rfl⟩ := hit
    simp [Event.count]
  | claim lane k n value =>
    obtain ⟨rfl,eq⟩ := hit
    by_cases empty : (s.pairs k).pending = 0
    · rw [passive empty] at eq
      cases eq
      simp [Event.count,empty]
    · rw [active empty] at eq
      cases eq
      exact ⟨rfl,fun _ => rfl⟩

theorem Issued.advance (hit : Issued .standard s e t) (room : s.next.toNat + e.count < 2^64) :
    t.next.toNat = s.next.toNat + e.count := by
  rw [hit.counter.1,UInt64.toNat_add]
  have width : e.count < 2^64 := by omega
  simp [Nat.mod_eq_of_lt width,Nat.mod_eq_of_lt room]

def width (es : List Event) := (es.map Event.count).sum

def Within (start stop : Nat) (e : Event) :=
  0 < e.count → start ≤ e.first.toNat ∧ e.first.toNat + e.count ≤ stop

def Earlier (a b : Event) :=
  0 < a.count → 0 < b.count → a.first.toNat + a.count ≤ b.first.toNat

structure Partition (begin_ end_ : Nat) (es : List Event) : Prop where
  extent : end_ = begin_ + width es
  covers : ∀ e ∈ es, Within begin_ end_ e
  ordered : es.Pairwise Earlier

theorem History.ranges (h : History .standard s es t) (room : s.next.toNat + width es < 2^64) :
    Partition s.next.toNat t.next.toNat es := by
  induction h with
  | nil => exact ⟨by simp [width],by simp,by simp⟩
  | @cons s e u es z issue rest ih =>
    have eq : width (e::es) = e.count + width es := by simp [width]
    have moved := issue.advance (by omega)
    obtain ⟨end_,inside,ordered⟩ := ih (by omega)
    refine ⟨by omega,?_,.cons ?_ ordered⟩
    · intro a mem pos
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [issue.counter.2 (by omega)]
        omega
      · obtain ⟨low,high⟩ := inside _ mem pos
        omega
    · intro b mem pos used
      obtain ⟨low,_⟩ := inside b mem used
      rw [issue.counter.2 (by omega)]
      omega

theorem Trace.private_ranges (cert : Certificate text mode) (h : Trace cert.kernel.claim (.free s) es (.free t))
    (start : s.next = cert.kernel.counter.initial) (room : width es < 2^63) :
    Partition (2^63) t.next.toNat es := by
  have initial : s.next.toNat = 2^63 := by rw [start,cert.first]; decide
  have fits : s.next.toNat + width es < 2^64 := by omega
  simpa only [initial] using (h.serial cert).ranges fits

end Vive.C.Service.Runtime.Banking
