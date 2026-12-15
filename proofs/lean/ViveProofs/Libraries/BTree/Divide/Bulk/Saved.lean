-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Bulk.Drained

namespace ViveProofs.Libraries.BTree.Divide.Slice

open Vive.Core Reference
open Resident.Stable (Indices)
variable {v : Arena} {x : Slice v}

/-- Each transferred pair leaves its old address in the
    destination's link allocation until recycling completes. -/
structure Saved (x : Slice v) (first : Nat) (initial now : Indices) : Prop extends Indices.Same initial now where
  map : ∀ i, first≤i → i<x.n → now.map i=x.slot i

theorem Saved.write (s : x.Saved (j+1) w z) (low : j<x.n) (room : x.n≤w.size) :
    x.Saved j w (z.write j (x.slot j)) := by
  refine ⟨s.toSame.trans ⟨rfl,Indices.size_write⟩,fun i start live => ?_⟩
  by_cases here : i=j
  · subst i
    exact z.at_write (by have := s.size;omega) (v.slot_fit (x.live low))
  rw [z.kept (by omega)]
  exact s.map _ (by omega) live

structure Transit (x : Slice v) (base : Arena) (n : Nat) (src dst : Array (Option Value)) (links : Indices) : Prop where
  low : n≤x.n
  src : x.Drained n src
  dst : x.Fill true (x.n-n) dst
  save : x.Saved n base.links links

namespace Transit

variable {src dst : Array (Option Value)}

theorem start (b : Buffer x u) : x.Transit u x.n v.cells u.cells u.links :=
  ⟨Nat.le_refl _,.start _,by rw [Nat.sub_self,b.cells];exact .empty _ _,.refl _,by omega⟩

theorem open_ (t : x.Transit u (i+1) src dst w) : dst[i]?=some none := by
  have low := t.low
  have j : x.pos true (x.n-(i+1))=i := by unfold pos;simp;omega
  rw [←j]
  exact t.dst.open_ (by omega)

theorem transfer (t : x.Transit u (i+1) src dst w) (buf : Buffer x u) :
    x.Transit u i (src.set! (x.slot i) none) (dst.set! i (some (v.pair (x.start+i)))) (w.write i (x.slot i)) := by
  have low := t.low
  have dst := t.dst.put (by omega)
  rw [show x.pos true (x.n-(i+1))=i by unfold pos;simp;omega,show x.n-(i+1)+1=x.n-i by omega] at dst
  exact ⟨by omega,t.src.take (by omega),dst,t.save.write (by omega) (Nat.le_trans x.limit buf.links)⟩

end Transit
end ViveProofs.Libraries.BTree.Divide.Slice
