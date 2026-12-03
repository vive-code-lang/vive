-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Counted.State

/-! Propagate the physical loop counter through a jump, an ordinary
    body statement, the source index update and the final increment. -/
namespace ViveProofs.Renderer.Views.CountedLoop
open Vive C.Views C.Views.Counted
variable {c : Cursor} {w : C.Views.Worker} {f dst : Frame} {x n : UInt64} {i j : Nat}

private theorem body (h : At c w f i j x n) (live : c.lap.toNat < c.laps.toNat)
    (inside : c.loop.has dst.label) (idx : readWord dst.slots i = some (borrowed c.loop dst.label x))
    (lim : readWord dst.slots j = some n) : At c w dst i j x n :=
  ⟨h.shape,inside,h.room,fun _ => live,h.remains,h.cache,idx,lim⟩

private theorem plusOne {x n : UInt64} (h : x.toNat < n.toNat) : (x+1).toNat = x.toNat+1 := by
  have bound := UInt64.toNat_lt n
  rw [UInt64.toNat_add]
  change (x.toNat + 1) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

private theorem repeatAt (h : At c w f i j x n) (here : f.label ≠ c.loop.head) (tail : c.loop.tail f.label) :
    At c.advance w {f with label := c.loop.head} i j (x+1) n := by
  have live := h.active here
  have remains := h.remains
  have step_ := plusOne live
  have next := plusOne (x := x) (n := n) (by omega)
  refine ⟨h.shape,h.shape.2.1,?_,fun impossible => (impossible rfl).elim,?_,?_,?_,h.limit⟩
  · change (c.lap+1).toNat ≤ c.laps.toNat
    omega
  · change (x+1).toNat + (c.laps.toNat - (c.lap+1).toNat) = n.toNat
    omega
  · simp [Cursor.advance,h.cache,UInt64.mul_add]
  · simpa [Cursor.advance,borrowed,tail,h.shape.2.2.1] using h.index

private theorem untouched {vars : Vars} {s t : Slots} {b : Statement} (ok : retains vars b.block i)
    (upd : Update vars s b.block t) : readWord t i = readWord s i := by
  generalize eq : b.block = op at upd ok
  cases upd with
  | same => rfl
  | word target put =>
    obtain ⟨j,slot,tail⟩ := Option.bind_eq_some.mp put
    obtain ⟨_,_,e⟩ := Option.bind_eq_some.mp tail
    cases e
    have apart : j ≠ i := by simpa [retains,target,slot] using ok
    simp [readWord,apart]
  | ref _ => cases b <;> cases eq

private theorem updated {vars : Vars} {p : C.Scalar.Place} {s t : Slots} (pos : word? vars p = some i)
    (other : i ≠ j) (put : putWord vars s p value_ = some t) :
    readWord t i = some value_ ∧ readWord t j = readWord s j := by
  obtain ⟨k,slot,tail⟩ := Option.bind_eq_some.mp put
  cases Option.some.inj (slot.symm.trans (wide pos).1)
  obtain ⟨_,ok,e⟩ := Option.bind_eq_some.mp tail
  have bound : i < s.size := by unfold guard at ok; split at ok <;> first | assumption | contradiction
  cases e
  simp [readWord,bound,other,convert,(wide pos).2]

private theorem stepping (h : At c w f i j x n) (here : f.label ≠ c.loop.head) (tail : c.loop.tail f.label = false)
    (inc : c.loop.increment op) (ran : op.eval w.vars f.slots f.heap = some (.running dst)) (inside : c.loop.has dst.label) :
    At c w dst i j x n := by
  unfold Loop.increment at inc
  split at inc <;> try contradiction
  obtain ⟨rfl,rfl,latch⟩ := inc
  have val := integer (increased (h.position tail))
  simp only [Block.eval,val,Option.bind_eq_bind,Option.some_bind] at ran
  obtain ⟨out,put,eq⟩ := Option.bind_eq_some.mp ran
  cases eq
  obtain ⟨idx,lim⟩ := updated h.shape.1.1 h.shape.1.2.2.1 put
  exact body h (h.active here) inside (by simpa [borrowed,latch] using idx) (lim.trans h.limit)

theorem At.next (h : At c w f i j x n) (hit : c.loop.rows.lookup f.label = some raw)
    (ran : (c.loop.proposal f.label raw).eval w.vars f.slots f.heap = some (.running dst))
    (more : c.follow f.label dst.label = some later) : Tracked later w dst := by
  have row := (site h.shape hit).2
  have inside : c.loop.has dst.label := by unfold Cursor.follow at more; split at more <;> first | assumption | contradiction
  by_cases head : f.label = c.loop.head
  · simp only [head,↓reduceIte] at row
    unfold Loop.begin at row
    split at row <;> try contradiction
    have test_ := h.check head
    simp only [Loop.proposal,Loop.project,head,beq_self_eq_true,↓reduceIte,Statement.block,Block.eval,test_,
      Option.bind_eq_bind,Option.some_bind] at ran
    have isHead : c.loop.tail f.label = false := by rw [head,h.shape.2.2.1]
    have eq : c = later := by simpa [Cursor.follow,inside,isHead] using more
    subst later
    by_cases live : c.lap < c.laps <;> simp [live] at ran <;> cases ran
    · exact ⟨_,_,_,_,body h (UInt64.lt_iff_toNat_lt.mp live) inside (by simpa [borrowed,row.2.2,isHead] using h.index) h.limit⟩
    · simp [h.shape.2.2.2.1] at inside
  simp only [head,↓reduceIte] at row
  by_cases tail : c.loop.tail f.label
  · have r : raw = .jump c.loop.next := by simpa [Loop.tail,hit] using tail
    subst raw
    simp [Loop.proposal,Loop.project,head,Statement.block,Block.eval] at ran
    cases ran
    have eq : c.advance = later := by simpa [Cursor.follow,inside,tail] using more
    subst later
    exact ⟨_,_,_,_,repeatAt h head tail⟩
  have eq : c = later := by simpa [Cursor.follow,inside,tail] using more
  subst later
  rcases row.resolve_left tail with inc | ⟨idx,lim,edge⟩
  · exact ⟨_,_,_,_,stepping h head (by simpa using tail) inc ran inside⟩
  obtain ⟨target,upd⟩ := Block.successor ran
  have ordinary := edge _ target
  refine ⟨_,_,_,_,body h (h.active head) inside ?_ ((untouched lim upd).trans h.limit)⟩
  rw [untouched idx upd]
  simpa [borrowed,ordinary.2.2,tail] using h.index

end ViveProofs.Renderer.Views.CountedLoop
