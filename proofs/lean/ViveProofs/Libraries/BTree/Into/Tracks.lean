-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Residents
import ViveProofs.Libraries.BTree.Range.Receipts

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

abbrev split (v : Arena) := v.links.size / 2
def zone (v : Arena) (b : Bool) : Region :=
  if b then ⟨v,1,split v,v.links.size⟩ else ⟨v,0,0,split v⟩

@[simp] theorem zone_arena (v : Arena) (b : Bool) : (zone v b).v = v := by cases b <;> rfl
@[simp] theorem zone_dir (v : Arena) (b : Bool) : (zone v b).r = dir b := by cases b <;> rfl
theorem zone_cap (v : Arena) (b : Bool) : (zone v b).floor ≤ (zone v b).cap ∧ (zone v b).cap ≤ v.links.size := by
  have := Nat.div_le_self v.links.size 2
  cases b <;> simp [zone,split,this]

structure Fits (v : Arena) (height : Nat) : Prop where
  tree : Shape v height
  path : v.links.size < UInt64.size
  capacity : 2*needed v height ≤ v.links.size

theorem Fits.of_reserve (h : Shape v z) (path : v.links.size < UInt64.size)
    (space : 0 < v.n → max 4 v.n ≤ v.links.size) : Fits v z :=
  ⟨h,path,by
    by_cases live : 0 < v.n
    · exact Nat.le_trans (reserve v h) (space live)
    · simp [needed,depthWords,live]⟩

theorem Fits.room (h : Fits v z) (live : 0 < v.n) (b : Bool) :
    (zone v b).floor+2*z ≤ (zone v b).cap := by
  have space := h.capacity
  simp only [needed,depthWords,live,↓reduceIte] at space
  unfold Indices.size at space
  cases b <;> simp [zone,split] <;> omega

def start (v : Arena) (b : Bool) := first (dir b) 0 v.n

/-- A cold stack has not yet traversed a root. A prepared stack
    represents the interval from the current cut to the far end. -/
inductive Track (v : Arena) (b : Bool) (s : Tape) : Nat → Prop where
  | cold (blank : s.used = (zone v b).floor) : Track v b s (start v b)
  | warm (ok : (zone v b).Ready s k) : Track v b s k

theorem Track.depth (h : Track v b s k) : s.used ≤ (zone v b).cap := by
  cases h with
  | cold eq => rw [eq]; exact (zone_cap v b).1
  | warm h => exact h.stack.index.2

theorem other (v : Arena) (b : Bool) (left : (zone v (!b)).floor ≤ j) (right : j < (zone v (!b)).cap) :
    ¬Resident.Stable.In (zone v b).floor (zone v b).cap j := by
  cases b <;> simp [zone,Resident.Stable.In] at * <;> omega

theorem Track.kept (h : Track v (!b) s k) (used : t.used = s.used) (ch : (zone v b).Changed s t) :
    Track v (!b) t k := by
  cases h with
  | cold eq => exact .cold (used.trans eq)
  | warm h =>
    refine .warm ⟨by rw [ch.size]; exact h.fits,by rw [ch.size]; exact h.length,?_⟩
    rw [used]
    exact h.stack.agree fun i lo hi => ch.outside i (other v b lo (Nat.lt_of_lt_of_le hi h.stack.index.2))

def whole (v : Arena) : Interval := ⟨0,v.n⟩

structure Cursor where
  path : Indices
  front : Nat
  back : Nat
  cells : Array (Option Value)

def Cursor.side (s : Cursor) (b : Bool) := Tape.mk s.path (if b then s.back else s.front)
def Cursor.take (s : Cursor) (back : Bool) (slot : Nat) (out : Tape) : Cursor :=
  ⟨out.path,if back then s.front else out.used,if back then out.used else s.back,s.cells.set! slot none⟩

def value (v : Arena) (s : Cursor) (x : Interval) := Value.record [v.table,.indexed x.length s.cells,
    .owner s.path.id_ s.path.table,.word v.root.toUInt64,.word (split v).toUInt64,.word s.front.toUInt64,.word s.back.toUInt64]

def begin_ (v : Arena) := Cursor.mk v.links 0 (split v) v.cells

structure Consuming (v : Arena) (s : Cursor) (x : Interval) : Prop where
  items : Residents v.toStore x s.cells
  same : v.links.Same s.path
  track : ∀ b, Track v b (s.side b) (x.cut b)

theorem Consuming.init : Consuming v (begin_ v) (whole v) :=
  ⟨.initial v.toStore,.refl _,fun b => by cases b <;> exact .cold rfl⟩

theorem taken {s : Cursor} (b : Bool) : (s.take b i tape).side b = tape := by cases b <;> rfl

theorem Consuming.next (h : Consuming v s x) (active : x.live) (b : Bool)
    (next_ : (zone v b).Ready t ((x.next b).cut b)) (effect : (zone v b).Changed (s.side b) t) :
    Consuming v (s.take b (v.slot (x.rank b)) t) (x.next b) := by
  refine ⟨h.items.take active b,h.same.trans effect.toSame,?_⟩
  intro d
  by_cases eq : d = b
  · subst d
    rw [taken]
    exact .warm next_
  · have equal : d = !b := by cases d <;> cases b <;> simp_all
    rw [equal]
    have cut : (x.next b).cut (!b) = x.cut (!b) := by cases b <;> simp [Interval.next,Interval.cut,active]
    rw [cut]
    apply (h.track (!b)).kept
    · cases b <;> rfl
    · exact effect

end Into

end ViveProofs.Libraries.BTree
