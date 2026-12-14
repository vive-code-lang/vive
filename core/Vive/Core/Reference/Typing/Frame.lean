-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Frame
import Vive.Core.Typing.Operands
import Vive.Core.Reference.FrameOccupancy.Facts

/-! Interpret a declarative frame in the slots of a Reference activation.
    A weakened scalar may be absent, but every stored value, including one
    retained at a join, has its declared physical representation. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (Shaped layout Matches Fact Facts)

variable {resources : Resources}

theorem byte_layout (bytes : Ty.isByteView t) : layout rs t = .bytes := by cases t <;> first | rfl | contradiction

theorem octet_layout (bytes : (Ty.octetCarrier t).isByteView) : layout rs t = .bytes := by
  unfold Ty.octetCarrier at bytes
  split at bytes
  · rfl
  · exact byte_layout (by simpa using bytes)

theorem mutable_byte_layout (bytes : Ty.octetCarrier t = .mutbytes) : layout rs t = .bytes := by
  apply octet_layout
  rw [bytes]; rfl

def partitionState (state : SlotState) := state matches .partitioned ..

structure Cell [Resources] (rs : List Record) (t : Ty) (state : SlotState) (v : Option Value) : Prop where
  present : state ≠ .maybeScalar → v.isSome = occupied state
  typed : ∀ x, v = some x → Shaped rs (layout rs t) x
  partition : partitionState state → t.isWindow = false

theorem Cell.vacant : Cell rs t .vacant none :=
  ⟨fun _ => rfl, fun _ h => by contradiction, fun h => by contradiction⟩

theorem Cell.live (held : occupied state) (typed : Shaped rs (layout rs t) v) : Cell rs t state (some v) :=
  ⟨fun _ => held.symm, fun _ eq => Option.some.inj eq ▸ typed, by cases state <;> first | contradiction | exact fun h => by contradiction⟩

theorem Cell.get (cell : Cell rs t state v) (held : occupied state) :
    ∃ x, v = some x ∧ Shaped rs (layout rs t) x := by
  have known : state ≠ .maybeScalar := by rintro rfl; contradiction
  obtain ⟨x, atSlot⟩ := Option.isSome_iff_exists.mp ((cell.present known).trans held)
  exact ⟨x, atSlot, cell.typed x atSlot⟩

theorem Cell.weaken (cell : Cell rs slot.ty old v) (weak : Weakens slot old now) :
    Cell rs slot.ty now v := by
  rcases weak with rfl | ⟨_, rfl, _⟩ | ⟨read, _, toRead, _⟩
  · exact cell
  · exact ⟨fun h => (h rfl).elim, cell.typed, fun h => by contradiction⟩
  · have before : occupied old := by unfold reader at read; split at read <;> first | rfl | contradiction
    have after : occupied now := by unfold unprojected at toRead; split at toRead <;> first | rfl | contradiction
    obtain ⟨_, rfl, h⟩ := cell.get before
    exact .live after h

structure Realizes [Resources] (g : Env) (f : Frame) (s : Slots) : Prop where
  width : f.size = g.slots.size
  size : s.size = f.size
  slot : ∀ i : Nat, Cell g.records (g.ty i) f[i]! s[i]!

theorem Realizes.extend {a b : Resources} (h : @Realizes a g f s) (weak : a.Extension b) : @Realizes b g f s := by
  obtain ⟨width, size, slots⟩ := h
  refine ⟨width, size, fun i => ?_⟩
  obtain ⟨live, item, part⟩ := slots i
  exact ⟨live, fun v eq => (item v eq).extend weak, part⟩

theorem Realizes.forget (h : Realizes g f s) : @Realizes Resources.unrestricted g f s :=
  h.extend resources.unrestrict

theorem Realizes.weaken (state : Realizes g f s) (fit : Fits g f next) : Realizes g next s := by
  refine ⟨fit.2.1, state.size.trans (fit.1.trans fit.2.1.symm), fun i => ?_⟩
  exact (state.slot i).weaken (by
    simpa only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, show (default : SlotState) = .vacant from rfl]
      using fit.get i)

theorem Realizes.put (h : Realizes g f s) (new : Cell g.records (g.ty i) state v) :
    Realizes g (f.setIfInBounds i state) (s.set! i v) := by
  refine ⟨by simp [h.width], by simp [Array.set!_eq_setIfInBounds, h.size], fun j => ?_⟩
  simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds, h.size]
  by_cases same : i = j
  · cases same
    by_cases inside : i < f.size <;> simp only [inside, ↓reduceIte, Option.getD_some, Option.getD_none]
    · exact new
    · exact Cell.vacant
  · simpa only [same, ↓reduceIte, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using h.slot j

theorem Realizes.write (h : Realizes g f s) (known : occupied state) (typed : Shaped g.records (layout g.records (g.ty i)) v) :
    Realizes g (f.setIfInBounds i state) (s.set! i (some v)) :=
  h.put (Cell.live known typed)

theorem Realizes.clear (h : Realizes g f s) (i : Nat) :
    Realizes g (f.setIfInBounds i .vacant) (s.set! i none) := h.put Cell.vacant

theorem Realizes.read (h : Realizes g f s) (live : Holds f i true) :
    ∃ v, liveAt s i = .ok v ∧ Shaped g.records (layout g.records (g.ty i)) v := by
  obtain ⟨cell, hit, ready⟩ := live
  obtain ⟨x, atSlot, typed⟩ := (h.slot i).get (by simpa [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hit] using ready)
  exact ⟨_, by simp only [liveAt, ← CallInventory.value_eq_join, atSlot], typed⟩

theorem Realizes.byteRegion (h : Realizes g f s) (kind : layout g.records (g.ty i) = .bytes)
    (read : readByteView s i = .ok v) : Resources.admits v.region := by
  have value := (h.slot i).typed _ (readByteView_iff.mp read)
  rw [kind] at value
  cases value
  assumption

theorem Realizes.textRegion (h : Realizes g f s) (kind : g.ty i = .host .text)
    (read : readByteView s i = .ok v) : Resources.text v := by
  have value := (h.slot i).typed _ (readByteView_iff.mp read)
  rw [kind] at value
  cases value
  assumption

theorem Realizes.presence (h : Realizes g f s) (specified : Holds f i b) : s[i]!.isSome = b := by
  cases b with
  | false =>
    change f[i]? = some .vacant at specified
    have eq : f[i]! = .vacant := by simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, specified]
    have cell := h.slot i
    rw [eq] at cell
    exact cell.present (by decide)
  | true =>
    obtain ⟨v, hit, _⟩ := h.read specified
    rw [FrameOccupancy.Composition.source_slot hit]
    rfl


private theorem Realizes.mark (h : Realizes g f s) (cell : Cell g.records (g.ty i) state s[i]!) :
    Realizes g (f.setIfInBounds i state) s := by
  have put := h.put cell
  by_cases valid : i < s.size
  · simpa [Array.set!_eq_setIfInBounds, Array.setIfInBounds, getElem!_pos s i valid, valid] using put
  · simpa [Array.set!_eq_setIfInBounds, Array.setIfInBounds, valid] using put

private theorem Realizes.promotes (h : Realizes g f s) (window : (g.ty i).isWindow) :
    Cell g.records (g.ty i) (promote f ending i) s[i]! := by
  have cell := h.slot i
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, show (default : SlotState) = .vacant from rfl]
    at cell ⊢
  unfold promote WindowOrigins.update WindowOrigins.active WindowOrigins.parents
  split <;> try exact cell
  rename_i linked
  have present : occupied (f[i]?.getD .vacant) := by
    cases st : f[i]?.getD .vacant <;> rw [st] at cell linked <;> first | rfl | contradiction | skip
    have absent := cell.partition rfl
    rw [absent] at window
    contradiction
  obtain ⟨_, held, typed⟩ := cell.get present
  rw [held]
  cases WindowOrigins.sources f ending i <;> exact .live rfl typed

/-- Retiring an intermediate loan changes the named origins of a returned
    window while preserving its actual descriptor. -/
theorem Realizes.retire (h : Realizes g f s) (op : Op) : Realizes g (Typing.retire g f op) s := by
  have each (ids : List Nat) (allowed : ∀ i ∈ ids, (g.ty i).isWindow) {base : Frame}
      (ok : Realizes g base s) :
      Realizes g (ids.foldl (fun next i => next.setIfInBounds i (promote f (endingSlots op) i)) base) s := by
    induction ids generalizing base with
    | nil => exact ok
    | cons i rest ih =>
      exact ih (fun k mem => allowed k (.tail _ mem)) (ok.mark (h.promotes (allowed i (.head _))))
  unfold Typing.retire
  dsimp only
  split
  · exact h
  · exact each _ (fun _ mem => (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).1) h

/-- The physical facts for a typed context are a projection of the
    annotation and its declaration. -/
def row (g : Env) (f : Frame) : Facts :=
  Array.ofFn fun i : Fin f.size =>
    let k := layout g.records (g.ty i.val)
    if occupied f[i] then .data k else if f[i] = .maybeScalar then .possible k else .vacant

theorem Realizes.facts (h : Realizes g f s) : Matches g.records args (row g f) s := by
  refine ⟨by simp [row, h.size], fun i => ?_⟩
  by_cases valid : i < f.size
  · rw [getElem!_pos (row g f) i (by simpa [row] using valid)]
    simp only [row, Array.getElem_ofFn, Fin.getElem_fin]
    have cell := h.slot i
    rw [getElem!_pos f i valid] at cell
    split
    · exact cell.get (by assumption)
    split
    · exact cell.typed
    · have absent : s[i]!.isSome = false := (cell.present (by assumption)).trans (Bool.eq_false_iff.mpr (by assumption))
      cases hit : s[i]! <;> first | rfl | simp [hit] at absent
  · rw [getElem!_neg (row g f) i (by simpa [row] using valid)]; trivial

theorem live_fact (h : Holds f i true) : (row g f)[i]! = .data (layout g.records (g.ty i)) := by
  obtain ⟨state, seen, live⟩ := h
  obtain ⟨bound, rfl⟩ := Array.getElem?_eq_some_iff.mp seen
  rw [getElem!_pos (row g f) i (by simpa [row] using bound)]
  simp only [row, Array.getElem_ofFn, Fin.getElem_fin, live, if_true]


def Preserves [Resources] (g : Env) (op : Op) : Prop :=
  ∀ {f s policy m out}, Realizes g f s → HasOperands g op → Reads g f op → runOp policy s m op = .ok out →
    Realizes g (result g f op out.ok) out.slots

end Vive.Core.Reference.Typed
