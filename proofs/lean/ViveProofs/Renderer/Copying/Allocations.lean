-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Copying.Ordered
import ViveProofs.Renderer.Views.Aliases

/-! A flat address observes a live cell of its original array object.
    Distinct live cells have distinct addresses. Views may name the
    same cell. The flat heap is arbitrary outside live allocations. -/
namespace ViveProofs.Renderer.Copying.Allocations
open Vive.C.Copying Vive.C.Copying.Ordered

open Vive.C.Views (Location Bases Descriptor Heap)

def address (bases : Bases) (p : Location) := (bases p.region).toNat+p.offset

structure Placement (b : Bases) (m : Heap) : Prop where
  nonnull : ∀ p, p.live m → 0 < address b p
  bounded : ∀ p, p.live m → address b p < 2^64
  unique : ∀ p q, p.live m → q.live m → address b p = address b q → p = q

structure Mirror (b : Bases) (m : Heap) (flat : Bytes UInt8) : Prop extends Placement b m where
  reads : ∀ p, p.live m → p.load? m = some (flat (address b p))

variable {b : Bases} {m out : Heap} {flat : Bytes UInt8} {p q : Location} {r : Region}

noncomputable def flatten (b : Bases) (m : Heap) (a : Nat) : UInt8 := by
  classical
  exact if h : ∃ p : Location, p.live m ∧ address b p = a then (h.choose.load? m).getD 0 else 0

theorem Placement.mirror (layout : Placement b m) : Mirror b m (flatten b m) := by
  refine ⟨layout,?_⟩
  intro p hp
  have hit : ∃ q : Location, q.live m ∧ address b q = address b p := ⟨p,hp,rfl⟩
  have id_ := layout.unique hit.choose p hit.choose_spec.1 hp hit.choose_spec.2
  rw [flatten,dif_pos hit,id_,Location.load?,if_pos hp]
  rfl

theorem Placement.exact (layout : Placement b m) (live : p.live m) : (p.address b).toNat = address b p := by
  have fit := layout.bounded p live
  unfold address at fit ⊢
  rw [Location.address,UInt64.toNat_add,UInt64.toNat_ofNat_of_lt' (show p.offset < 2^64 by omega),
    Nat.mod_eq_of_lt fit]

@[simp] theorem address_plus (b : Bases) (p : Location) (offset : Nat) :
    address b (p.plus offset) = address b p + offset := by simp [address,Location.plus,Nat.add_assoc]

private theorem live (read : p.load? m = some x) : p.live m := by
  unfold Location.load? at read
  split at read <;> first | assumption | contradiction

theorem Placement.after (ok : Placement b m) (in_ : p.live m) : Placement b (p.put m v) where
  nonnull q pos := ok.nonnull q ((Views.live_after in_).mp pos)
  bounded q pos := ok.bounded q ((Views.live_after in_).mp pos)
  unique q r l h := ok.unique q r ((Views.live_after in_).mp l) ((Views.live_after in_).mp h)

private theorem changed (map : Mirror b m flat) (get : p.load? m = some byte) (sets : q.live m) :
    Mirror b (q.put m byte) ((Transfer.mk 1 (address b p) (address b q)).snapshot flat) := by
  refine ⟨map.toPlacement.after sets,?_⟩
  intro x pos
  have before := (Views.live_after sets).mp pos
  rw [Views.resolves sets]
  by_cases same : x = q
  · subst x
    simpa [Transfer.snapshot] using get.symm.trans (map.reads p (live get))
  · have ne : address b x ≠ address b q := fun eq => same (map.unique x q before sets eq)
    have outside : ¬(address b q ≤ address b x ∧ address b x < address b q + 1) := by omega
    rw [if_neg same,Transfer.snapshot,if_neg outside]
    exact map.reads x before

def Visit (b : Bases) (r : Region) (i : Nat) (m out : Heap) :=
  ∃ p q : Location, ∃ v, address b p = r.part r.src i 1 ∧ address b q = r.part r.dst i 1 ∧
    p.load? m = some v ∧ q.store? m v = some out

theorem Visit.descriptors {s t : Descriptor} (source : s.at? a = some p) (target : t.at? z = some q)
    (src : address b p = r.part r.src i 1) (dst : address b q = r.part r.dst i 1)
    (read : s.load? m a = some v) (write : t.store? m z v = some out) : Visit b r i m out :=
  ⟨p,q,v,src,dst,by simpa [Descriptor.load?,source] using read,by simpa [Descriptor.store?,target] using write⟩

theorem Visit.effect (h : Visit b r i m out) (initial : Mirror b m flat) :
    Mirror b out ((r.lane i 1).snapshot flat) := by
  obtain ⟨p,q,x,src,dst,read,write⟩ := h
  simp [Location.store?] at write
  rw [←write.2,Region.lane,←src,←dst]
  exact changed initial read write.1

inductive Walk (b : Bases) (r : Region) : Nat → Nat → Heap → Heap → Prop where
  | stop {m : Heap} : Walk b r i 0 m m
  | next {m out : Heap} (read : Visit b r i m n) (tail : Walk b r (i+1) k n out) : Walk b r i (k+1) m out

theorem Walk.append (prefix_ : Walk b r i k m mid) (step_ : Visit b r (i+k) mid out) :
    Walk b r i (k+1) m out := by
  induction prefix_ with
  | stop => exact .next step_ .stop
  | next first rest ih => exact .next first (ih (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using step_))

theorem Walk.effect (h : Walk b r i k m out) (initial : Mirror b m flat) : Mirror b out (lanes r 1 k i flat) := by
  induction h generalizing flat with
  | stop => exact initial
  | next head tail ih => exact ih (head.effect initial)

theorem Walk.disjoint (h : Walk b r 0 r.n m out) (initial : Mirror b m flat)
    (code : Vive.C.Copying.Checked header) (len : r.n ≤ maxSize) (sep : Disjoint r.n r.src r.dst) :
    ∃ updated, (read header).map (·.bytes maxSize r.n r.src r.dst flat) = some updated ∧ Mirror b out updated := by
  refine ⟨_,bytes code len sep flat,?_⟩
  have mapped := h.effect initial
  change Mirror b out (original r 1 r.n flat) at mapped
  rw [Ordered.independent (sep.imp_right Or.inl) (Nat.mul_one _)] at mapped
  exact mapped

theorem Walk.ordered (h : Walk b a.region 0 k m out) (initial : Mirror b m flat)
    (code : Vive.C.Copying.Ordered.Checked clang header) (fit : Ordered.Fits a k) (unit_ : a.width.toNat = 1) :
    ∃ updated, invoke header clang helpers a flat = some updated ∧ Mirror b out updated := by
  refine ⟨_,Ordered.linked code fit helpers flat,?_⟩
  rw [unit_]
  exact h.effect initial

end ViveProofs.Renderer.Copying.Allocations
