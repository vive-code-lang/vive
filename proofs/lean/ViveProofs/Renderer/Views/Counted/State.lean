-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Counted.Shape
import ViveProofs.Renderer.Views.Tiling.Span
import ViveProofs.Renderer.Views.Group.Order

/-! The current index plus the remaining trips equals the saved
    upper bound. At the latch the worker index has already advanced.
    The scoped counter and cached word advance on the backedge. -/
namespace ViveProofs.Renderer.Views.CountedLoop
open Vive C.Views C.Views.Counted Workers
variable {t : Loop} {c : Cursor} {p x n : UInt64} {get : C.Scalar.Lookup} {w : C.Views.Worker}

private theorem word (k : UInt64) : WordVal get (Counted.constant k) k := eval_literal (word_range k)

theorem scaled (lhs : WordVal get (operand idx) x) (k : UInt64) : WordVal get (scale idx k) (k*x) :=
  (eval_binary .mul (word k) lhs).trans (Words.mul k x)

theorem increased (lhs : WordVal get (operand idx) x) : WordVal get (bump idx) (x+1) :=
  (eval_binary .add lhs (word 1)).trans (Words.add x 1)

theorem saved (lhs : WordVal get (operand t.index) x) (h : t.inputs vars i j) :
    t.initial get = some (t.stride*x) := by
  cases memo : t.memo with
  | none => simp [Loop.initial,Loop.stride,memo]
  | some k =>
    have same : k.init = measured t.index k.stride := by simpa [memo] using h.2.2.2.2.2.2
    have prod : WordVal get (.binary .mul (operand t.index) (Counted.constant k.stride)) (x*k.stride) :=
      (eval_binary .mul lhs (word k.stride)).trans (Words.mul x k.stride)
    have sum := (eval_binary .add prod (word 0)).trans (Words.add (x*k.stride) 0)
    simpa [Loop.initial,Loop.stride,memo,same,measured,UInt64.mul_comm] using integer sum

def borrowed (t : Loop) (l : String) (x : UInt64) := if t.tail l then x+1 else x

structure At (c : Cursor) (w : C.Views.Worker) (f : Frame) (i j : Nat) (pos stop : UInt64) : Prop where
  shape : c.loop.shape w i j
  inside : c.loop.has f.label
  room : c.lap.toNat ≤ c.laps.toNat
  active : f.label ≠ c.loop.head → c.lap.toNat < c.laps.toNat
  remains : pos.toNat + (c.laps.toNat - c.lap.toNat) = stop.toNat
  cache : c.word = c.loop.stride*pos
  index : readWord f.slots i = some (borrowed c.loop f.label pos)
  limit : readWord f.slots j = some stop
  grid : Tile.Grid c.band c.lap c.laps pos

abbrev Tracked (c : Cursor) (w : C.Views.Worker) (f : Frame) := ∃ i j pos stop, At c w f i j pos stop

theorem opening (shape : t.shape w i j) (left : readWord slots i = some x) (right : readWord slots j = some n) :
    t.open? (lookup w.vars slots) = some none ∨
      ∃ cur, t.open? (lookup w.vars slots) = some (some cur) ∧ Tracked cur w ⟨t.head,slots,heap⟩ := by
  have lhs := cell shape.1.1 left
  have rhs := cell shape.1.2.1 right
  have val : value (lookup w.vars slots) t.gate.count = some (if x.toNat < n.toNat then n-x else 0) := by
    rw [shape.1.2.2.2.1]
    exact integer (Group.estimate_value rhs lhs)
  have init := saved lhs shape.1
  by_cases go : x.toNat < n.toNat
  · simp only [if_pos go] at val
    cases accept : t.gate.takes (n-x)
    · exact .inl (by simp [Loop.open?,val,accept])
    · right
      refine ⟨⟨t,0,n-x,t.stride*x,none⟩,by simp [Loop.open?,val,accept,init],i,j,x,n,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
      · exact shape
      · exact shape.2.1
      · exact Nat.zero_le _
      · exact fun h => (h rfl).elim
      · change x.toNat + ((n-x).toNat - 0) = n.toNat
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt go))]
        omega
      · rfl
      · simpa [borrowed,shape.2.2.1] using left
      · exact right
  · simp only [if_neg go] at val
    have reject : t.gate.takes 0 = false := by
      have min_ := shape.1.2.2.2.2.1
      simp [Ordered.takes,UInt64.not_le.mpr min_]
    exact .inl (by simp [Loop.open?,val,reject])

theorem At.live (h : At c w f i j x n) : c.active = decide (c.lap < c.laps) := h.grid.test

private theorem putSame {vars : Vars} {s : Slots} (key : word? vars p_ = some i) (read : readWord s i = some x) :
    putWord vars s p_ x = some s := by
  have got : s[i]? = some (some (.word x)) := by unfold readWord at read; split at read <;> cases read; assumption
  obtain ⟨bound,at_⟩ := Array.getElem?_eq_some_iff.mp got
  simp [putWord,(wide key).1,(wide key).2,bound,convert,guard,←at_,Array.setIfInBounds]

theorem At.assign (h : At c w f i j x n) : c.assign w.vars f = some f.slots := by
  unfold Cursor.assign
  by_cases top : f.label = c.loop.head <;> simp [top]
  cases e : c.band
  · simp
  have band := h.grid
  rw [e] at band
  have eq := band.1
  have got : readWord f.slots i = some c.lap := by simpa [borrowed,top,h.shape.2.2.1,eq] using h.index
  have same := putSame h.shape.1.1 got
  rw [h.live]
  by_cases lt : c.lap < c.laps
  · simpa [lt] using same
  · rw [UInt64.lt_iff_toNat_lt] at lt
    have eq := UInt64.toNat_inj.mp (Nat.le_antisymm h.room (Nat.le_of_not_gt lt))
    simpa [eq] using same

theorem At.position (h : At c w f i j x n) (done : c.loop.tail f.label = false) :
    WordVal (lookup w.vars f.slots) (operand c.loop.index) x :=
  cell h.shape.1.1 (by simpa [borrowed,done] using h.index)

theorem At.check (h : At c w f i j x n) (here : f.label = c.loop.head) :
    C.Views.test (lookup w.vars f.slots) c.loop.test = some (decide (c.lap < c.laps)) := by
  have lhs := h.position (here ▸ h.shape.2.2.1)
  have rhs := cell h.shape.1.2.1 h.limit
  have same := condition ((asWord lhs).lt (asWord rhs))
  have iff_ : x.toNat < n.toNat ↔ c.lap < c.laps := by
    rw [UInt64.lt_iff_toNat_lt]
    have := h.remains
    omega
  simpa [Loop.test,operand,UInt64.lt_iff_toNat_lt,iff_] using same

theorem At.cached (h : At c w f i j x n) (st : c.loop.tail f.label = false) :
    value (lookup w.vars f.slots) (Counted.constant c.word) = value (lookup w.vars f.slots) (scale c.loop.index c.loop.stride) := by
  rw [integer (word c.word),integer (scaled (h.position st) _),h.cache]

end ViveProofs.Renderer.Views.CountedLoop
