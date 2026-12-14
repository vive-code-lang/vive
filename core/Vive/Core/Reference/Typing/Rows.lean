-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Frame
import Vive.Core.Reference.FrameOccupancy.Inventory

/-! Reuse physical transfer lemmas for the declaration-order context.
    Each physical fact suffices for the corresponding typed slot. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (Matches Fact Facts layout Layout Edges)

variable {resources : Resources}

private def Entails [Resources] (rs : List Record) (ty : Ty) (state : SlotState) (fact : Fact) :=
  ∀ {args v}, fact.Holds rs args v → Cell rs ty state v

structure Describes [Resources] (g : Env) (f : Frame) (a : Facts) : Prop where
  width : f.size = g.slots.size
  size : a.size = f.size
  slot : ∀ (i : Nat), i < f.size → Entails g.records (g.ty i) f[i]! a[i]!

theorem Describes.realizes (good : Describes g f a) (actual : Matches g.records args a slots) :
    Realizes g f slots := by
  have size := actual.size.symm.trans good.size
  refine ⟨good.width, size, fun i => ?_⟩
  by_cases inside : i < f.size
  · exact good.slot i inside (actual.slot i)
  · rw [getElem!_neg f i inside, getElem!_neg slots i (by rwa [size])]
    exact .vacant

theorem Realizes.describes (st : Realizes g f s) : Describes g f (row g f) := by
  refine ⟨st.width, by simp [row], fun i inside => ?_⟩
  rw [getElem!_pos (row g f) i (by simpa [row] using inside)]
  simp only [row, Array.getElem_ofFn, Fin.getElem_fin, ← getElem!_pos f i inside]
  split
  · rintro args v ⟨x, rfl, typed⟩
    exact .live (by assumption) typed
  split
  · intro args v typed
    exact ⟨fun impossible => (impossible (by assumption)).elim, typed, (st.slot i).partition⟩
  · rintro args v rfl
    exact ⟨fun _ => (Bool.eq_false_iff.mpr (by assumption)).symm, fun _ impossible => by contradiction,
      (st.slot i).partition⟩

private theorem Describes.put (good : Describes g f a) (next : Entails g.records (g.ty i) state fact) :
    Describes g (f.setIfInBounds i state) (a.set! i fact) := by
  refine ⟨by simp [good.width], by simp [Array.set!_eq_setIfInBounds, good.size], fun j inside => ?_⟩
  simp only [Array.size_setIfInBounds] at inside
  simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds, good.size]
  by_cases same : i = j
  · cases same
    simpa only [inside, ↓reduceIte, Option.getD_some] using next
  · simpa only [same, ↓reduceIte, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using good.slot j inside

private theorem Entails.live (active : occupied state) (kind : Fact.kind fact = some (layout rs t)) :
    Entails rs t state fact := by
  intro _ _ live
  obtain ⟨_, rfl, typed⟩ := Fact.shaped live (.inr kind)
  exact .live active typed

theorem Describes.write (good : Describes g f a) (kind : Fact.kind fact = some (layout g.records (g.ty i))) :
    Describes g (f.setIfInBounds i (writeState g op i)) (a.set! i fact) :=
  good.put (Entails.live (writeState_occupied _ _ _) kind)

theorem Describes.clear (good : Describes g f a) (i : Nat) :
    Describes g (f.setIfInBounds i .vacant) (a.set! i .vacant) :=
  good.put (by rintro _ _ rfl; exact .vacant)

theorem Describes.update (good : Describes g f a) (has : Holds f i true)
    (kind : Fact.kind fact = some (layout g.records (g.ty i))) :
    Describes g f (a.set! i fact) := by
  obtain ⟨_, atSlot, live⟩ := has
  obtain ⟨bound, rfl⟩ := Array.getElem?_eq_some_iff.mp atSlot
  simpa [Array.setIfInBounds, bound] using good.put (Entails.live live kind)


theorem Describes.same (h : Describes g f a) (keep : a[i]! = fact) : Describes g f (a.set! i fact) := by
  cases keep
  by_cases valid : i < a.size
  · simpa [Array.set!_eq_setIfInBounds, Array.setIfInBounds, getElem!_pos a i valid, valid] using h
  · simpa [Array.set!_eq_setIfInBounds, Array.setIfInBounds, valid] using h

theorem Describes.clearMany (h : Describes g f a) (ids : List Nat) :
    Describes g (ids.foldl (fun f i => f.setIfInBounds i .vacant) f) (FrameOccupancy.Composition.clear a ids) := by
  induction ids generalizing f a with
  | nil => exact h
  | cons i rest ih => exact ih (h.clear i)


theorem positive (seen : Edges.observed rs args out e) (pass : out.ok) : Matches rs args e.yes out.slots := by
  simpa only [Edges.observed, pass, if_true] using seen

theorem stored_kind (shape : Layout) : (Fact.store shape).kind = some shape := by cases shape <;> rfl

theorem data_fits : (Fact.data shape).fits shape := .inr rfl


def Derived [Resources] (g : Env) (f : Frame) (rule : Option Edges) :=
  ∃ edges, rule = some edges ∧ Describes g f edges.yes

@[simp] theorem derived_some : Derived g f (some e) ↔ Describes g f e.yes := by simp [Derived]

def Published [Resources] (rs : List Record) (slots : Slots) (check : Option Edges) :=
  ∀ edges, check = some edges → Matches rs #[] edges.yes slots

theorem published_some : Published rs slots (some e) ↔ Matches rs #[] e.yes slots := by simp [Published]


theorem vacant_fact (h : Holds f i false) : (row g f)[i]! = .vacant := by
  obtain ⟨valid, eq⟩ := Array.getElem?_eq_some_iff.mp h
  rw [getElem!_pos (row g f) i (by simpa [row] using valid)]
  simp [row, eq, occupied]

theorem row_disposable (bound : i < f.size) (plain : Ownership.disposable g.records (.data (layout g.records (g.ty i)))) :
    Ownership.disposable g.records (row g f)[i]! := by
  rw [getElem!_pos (row g f) i (by simpa [row] using bound)]
  simp only [row, Array.getElem_ofFn, Fin.getElem_fin]
  split
  · exact plain
  · split <;> first | exact plain | rfl


theorem related_kind (basis k) : (Fact.relate basis k).kind = some k := by
  cases basis <;> first | rfl | exact stored_kind _

theorem Describes.takeRecord (st : Describes g f a) (src : Nat) (ids : List Nat) :
    Describes g (f.setIfInBounds src (takeState g f (.unpack src ids))) (a.set! src .vacant) := by
  apply st.put
  rintro _ _ rfl
  refine ⟨fun _ => (takeState_empty _ _ _).symm, fun _ h => by contradiction, ?_⟩
  exact takeState_partition

/-- Assignments fixed by their destination commute, including repeated
    assignments to the same position. -/
theorem assign_perm {xs ys : List Nat} (perm : xs.Perm ys) (v : Nat → SlotState) (f : Frame) :
    xs.foldl (fun s i => s.setIfInBounds i (v i)) f = ys.foldl (fun s i => s.setIfInBounds i (v i)) f := by
  induction perm generalizing f with
  | nil => rfl
  | cons i _ ih => exact ih (f.setIfInBounds i (v i))
  | swap i j rest =>
    by_cases eq : i = j
    · rw [eq]
    · simp only [List.foldl_cons]
      rw [Array.setIfInBounds_comm _ _ eq]
  | trans _ _ left right => exact (left f).trans (right f)

/-- The physical successor describes the typed frame. Conservation uses
    the write permissions and the capacity available before the step. -/
def Transfer [Resources] (g : Env) (f : Frame) (s : Slots) (m : Memory) (op : Op) (out : Effect) :=
  ∃ e, Describes g (result g f op true) e.yes ∧
    FrameOccupancy.Composition.Handled g.records #[] s m out e
      ((∀ i, (.write,i) ∈ (operands op).1 → Ownership.Room s i) ∧ Ownership.Asset.capacity.frame s ≤ m.held)

theorem Transfer.success (h : Transfer g f s m op out) (pass : out.ok) : Realizes g (result g f op true) out.slots := by
  obtain ⟨_,view,step⟩ := h
  exact view.realizes (positive step.next pass)

end Vive.Core.Reference.Typed
