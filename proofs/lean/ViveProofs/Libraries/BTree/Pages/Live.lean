-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Read

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)

/-- This permits a transient root with no separator and one
    live child. Its own children obey the degree-five minimum. -/
inductive Live (w : Indices) : Nat → Part → Prop where
  | gap : Live w 0 .gap
  | node {r : Row} (hdr : Header w a h r.count) (read : Read w a h r)
      (filled : ∀ i, i ≤ r.count → h ≠ 0 → 4 ≤ w.map (r.child i).addr)
      (kids : ∀ i, i ≤ r.count → Live w h (r.child i)) : Live w (h+1) (r.part a)

def Ready (w : Indices) (h : Nat) (x : Part) :=
  Live w h x ∧ (h ≠ 0 → 4 ≤ w.map x.addr)

def Family (w : Indices) (h : Nat) (r : Row) := ∀ i, i ≤ r.count → Ready w h (r.child i)

structure Block (w : Indices) (a h : Nat) (r : Row) : Prop where
  hdr : Header w a h r.count
  read : Read w a h r
  kids : Family w h r

theorem Block.live (b : Block w a h r) : Live w (h+1) (r.part a) :=
  .node b.hdr b.read (fun i hi => (b.kids i hi).2) (fun i hi => (b.kids i hi).1)

theorem Live.unpack (x : Live w (h+1) t) : ∃ r : Row, t = r.part t.addr ∧ Block w t.addr h r := by
  cases x with
  | node hdr read filled kids =>
    exact ⟨_,rfl,hdr,read,fun i hi => ⟨kids i hi,filled i hi⟩⟩

theorem Live.addr (x : Live w h t) (on : h ≠ 0) : Extent w t.addr ∧ t.addr ∈ t.pages := by
  cases x with
  | gap => exact (on rfl).elim
  | node hdr _ _ _ => exact ⟨hdr.toExtent,List.mem_cons_self⟩

theorem Block.edge (b : Block w a h r) (on : h ≠ 0) : w.map (a+10) ≠ 0 := by
  have first := b.read.child 0 (Nat.zero_le _) on
  have pos := ((b.kids 0 (Nat.zero_le _)).1.addr on).1.positive
  rw [Nat.add_zero] at first
  omega

namespace Family

variable {l r : Row}

theorem before (x : Family w h (l.join k r)) : Family w h l := by
  intro i low
  have g := x i (by simp only [Row.count_join];omega)
  rwa [Row.child_left l low] at g

theorem after (x : Family w h (l.join k r)) : Family w h r := by
  intro i low
  have g := x (l.count+1+i) (by simp only [Row.count_join];omega)
  rwa [Row.child_right] at g

theorem join (left : Family w h l) (right : Family w h r) : Family w h (l.join k r) := by
  intro i low
  rw [Row.count_join] at low
  by_cases lo : i ≤ l.count
  · rw [Row.child_left l lo];exact left i lo
  let j := i-(l.count+1)
  have pos : i=l.count+1+j := by unfold j;omega
  rw [pos,Row.child_right]
  exact right j (by omega)

theorem one (x : Ready w h c) : Family w h (.one c) := fun _ _ => x

end Family

end ViveProofs.Libraries.BTree.Pages
