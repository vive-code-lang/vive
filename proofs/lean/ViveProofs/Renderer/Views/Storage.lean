-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Worker
import ViveProofs.Renderer.Views.Pointers
import ViveProofs.Renderer.Workers.Storage

/-! The C frame has one typed object per declaration. A live source
    scalar has the same value in its C object. A byte descriptor uses
    the original allocation and offset, with an optional null pointer
    for an empty operand. Vacant source slots require no C read. -/
namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Interleaving
open C.Views (Vars)

def fieldValue : C.Views.Field → Reference.Value
  | .word n => .word n
  | .fields xs => .record (xs.map fieldValue)

private theorem dropField (x : C.Views.Field) (m : Reference.Memory) : Reference.release (fieldValue x) m = m := by
  induction x using C.Views.Field.rec
      (motive_2 := fun xs => (xs.map fieldValue).foldr (fun v t => Reference.release v t) m = m)
  case word => simp [fieldValue,Reference.release]
  case fields _ ih => simpa [fieldValue,Reference.release] using ih
  case nil => rfl
  case cons _ _ head rest => simp [rest,head]

def Descriptors (vars : Vars) (s : Reference.Slots) :=
  ∀ {p i xs}, C.Views.view? vars p = some i → s[i]? ≠ some (some (.record xs))

inductive Holds (m : Reference.Memory) : Reference.Value → C.Views.Value → Prop where
  | octet : Holds m (.octet n) (.word n.toUInt64)
  | fp : Holds m (.fp p bits) (.word bits.toNat.toUInt64)
  | aggregate : Holds m (.record (xs.map fieldValue)) (.aggregate xs)
  | loan : Holds m (.reference (.word x)) (.loan home x)
  | word : Holds m (.word x) (.word x)
  | view (encoded : Encodes d v) (backed : Backed m v) : Holds m (.byteView v) (.view d)

/-- The physical row can omit word positions. Every parameter
    is allocated. A local is observable when it has a C name. -/
structure Positions where
  params : Nat
  vars : Vars

abbrev Locations := Option Positions

abbrev Present (homes : Locations) (i : Nat) :=
  match homes with
  | none => True
  | some h => i < h.params ∨ C.Views.namedAt h.vars i

abbrev Extent (homes : Locations) (n width : Nat) :=
  match homes with
  | none => width = n
  | some _ => n ≤ width

def Required (homes : Locations) (i : Nat) (v : Reference.Value) :=
  ∀ x, v = .word x → Present homes i

/-- The named positions used by a parsed operation belong to the
    relation, in either a complete frame or a sparse one. -/
class Named (homes : Locations) (vars : Vars) : Prop where
  named : ∀ i, C.Views.namedAt vars i → Present homes i

instance : Named none vars := ⟨fun _ _ => True.intro⟩
instance : Named (some ⟨n,vars⟩) vars := ⟨fun _ h => .inr h⟩

structure Storage (n : Nat) (m : Reference.Memory) (s : Reference.Slots) (c : C.Views.Slots)
    (homes : Locations := none) : Prop where
  width : Extent homes n s.size
  size : Extent homes n c.size
  paired : ∀ {i : Nat} {v}, s[i]? = some (some v) → Required homes i v → ∃ u, c[i]? = some (some u) ∧ Holds m v u

abbrev Resident (n : Nat) (vars : Vars) (m : Reference.Memory) (s : Reference.Slots) (c : C.Views.Slots) :=
  Storage vars.length m s c (some ⟨n,vars⟩)

abbrev FrameStore (w : C.Views.Worker) := Resident w.params.length w.vars

namespace Storage
variable {i n : Nat} {s : Reference.Slots} {c : C.Views.Slots} {m : Reference.Memory}

variable {homes : Locations}

theorem physical (h : Storage n m s c homes) : n ≤ c.size := by
  have size := h.size
  cases homes
  · exact Nat.le_of_eq size.symm
  · exact size

theorem physical_bound (h : Storage n m s c homes) (bound : i < n) : i < c.size := Nat.lt_of_lt_of_le bound h.physical

theorem covers (h : Storage n m s c homes) : n ≤ s.size := by
  have width := h.width
  cases homes
  · exact Nat.le_of_eq width.symm
  · exact width

theorem inside (h : Storage n m s c homes) (bound : i < n) : i < s.size := Nat.lt_of_lt_of_le bound h.covers

theorem has (h : Storage n m s c homes) (value_ : s[i]? = some (some v))
    (visible : Present homes i := by trivial) : ∃ u, c[i]? = some (some u) ∧ Holds m v u :=
  h.paired value_ fun _ _ => visible

theorem atWord (h : Storage n m s c homes) (held : s[i]? = some (some (.word x)))
    (visible : Present homes i := by trivial) :
    c[i]? = some (some (.word x)) := by
  obtain ⟨_,c,eq⟩ := h.has held visible
  cases eq
  exact c

theorem atFP (h : Storage n m s c homes) (hit : s[i]? = some (some (.fp p bits))) :
    c[i]? = some (some (.word bits.toNat.toUInt64)) := by
  obtain ⟨_,cell,match_⟩ := h.paired hit (by intro _; simp)
  cases match_
  exact cell

theorem word (h : Storage n m s c homes) (read : readArg s (.reg i) = .ok x)
    (visible : Present homes i := by trivial) : C.Views.readWord c i = some x := by
  obtain ⟨v,live,e⟩ := Result.bind_ok read
  cases v <;> cases e
  simp [C.Views.readWord,h.atWord (Workers.live_cell live) visible]

theorem view (h : Storage n m s c homes) (read : readByteView s i = .ok v) :
    ∃ d, C.Views.readView c i = some d ∧ Encodes d v ∧ Backed m v := by
  obtain ⟨value,live,e⟩ := Result.bind_ok read
  cases value <;> cases e
  obtain ⟨_,c,eq⟩ := h.paired (Workers.live_cell live) (by intro _; simp)
  cases eq with
  | view enc backed => exact ⟨_,by simp [C.Views.readView,c],enc,backed⟩

theorem length {len : Nat} (h : Storage n m s c homes) (read : readLength s i = .ok len)
    (shape : ∀ xs, s[i]? ≠ some (some (.record xs))) :
    ∃ d, C.Views.readView c i = some d ∧ d.len = len.toUInt64 := by
  obtain ⟨value,live,e⟩ := Result.bind_ok read
  obtain ⟨_,c,eq⟩ := h.paired (Workers.live_cell live) (by intro w eq; subst value; contradiction)
  cases eq with
  | word => contradiction
  | fp | octet => contradiction
  | aggregate => exact (shape _ (Workers.live_cell live)).elim
  | loan => contradiction
  | @view d v enc backed =>
    cases e
    exact ⟨d,by simp [C.Views.readView,c],by rw [←enc.length]; simp⟩

theorem release (h : Storage n m s c homes) (live : liveAt s i = .ok v) : Reference.release v m = m := by
  by_cases word_ : ∃ x, v = .word x
  · obtain ⟨_,rfl⟩ := word_; rw [Reference.release]
  obtain ⟨_,_,eq⟩ := h.paired (Workers.live_cell live) fun x eq => (word_ ⟨x,eq⟩).elim
  cases eq <;> try {simp [Reference.release]}
  rename_i xs _
  simpa only [fieldValue] using dropField (.fields xs) m

theorem clear (h : Storage n m s c homes) (i) : Storage n m (s.set! i none) c homes := by
  refine ⟨by simpa using h.width,h.size,?_⟩
  intro j v found need
  by_cases eq : i = j
  · subst j
    have bound : i < s.size := by simpa using (Array.getElem?_eq_some_iff.mp found).1
    simp [bound] at found
  · apply h.paired _ need
    simpa [eq] using found

theorem inherit (h : Storage n m s c homes) : Storage n m s (C.Views.inherit c) homes := by
  refine ⟨h.width,by simpa using h.size,?_⟩
  intro i v got need
  obtain ⟨u,held,align⟩ := h.paired got need
  refine ⟨u.inherit,by simp [C.Views.inherit,held],?_⟩
  cases align with
  | octet => exact .octet
  | fp => exact .fp
  | aggregate => exact .aggregate
  | loan => exact .loan
  | word => exact .word
  | view enc back => exact .view enc back

theorem updated (h : Storage n m s c homes) (bound : i < n) (eq : Holds m v u) :
    Storage n m (s.set! i (some v)) (c.set! i (some u)) homes := by
  refine ⟨by simpa using h.width,by simp [h.size],?_⟩
  intro j w found need
  by_cases same : i = j
  · subst j
    simp [h.inside bound] at found
    subst w
    exact ⟨_,by simp [h.physical_bound bound],eq⟩
  · simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne same] at found ⊢
    exact h.paired found need

theorem after (h : Storage n m s c homes) (edit : Confined range m m') : Storage n m' s c homes := by
  refine ⟨h.width,h.size,?_⟩
  intro i v at_ need
  obtain ⟨u,pos,cell⟩ := h.paired at_ need
  refine ⟨u,pos,?_⟩
  cases cell with
  | octet => exact .octet
  | fp => exact .fp
  | aggregate => exact .aggregate
  | loan => exact .loan
  | word => exact .word
  | view enc bound => exact .view enc (bound.imp_right edit.valid)

theorem enter (h : Storage n m s c) (v : VacantLocals q k) :
    Storage (n+k) m (entrySlots q s) (c ++ Array.replicate k none) := by
  rw [entry_vacant_locals v]
  refine ⟨by simp [h.width],by simp [h.size],?_⟩
  intro i val hit _
  by_cases left : i < n
  · rw [Array.getElem?_append_left (by rwa [h.width])] at hit
    rw [Array.getElem?_append_left (by rwa [h.size])]
    exact h.has hit
  · rw [Array.getElem?_append_right (by rw [h.width]; omega),Array.getElem?_replicate] at hit
    split at hit <;> cases hit

theorem unavailable (h : Storage n m s c homes) (dead : ¬Present homes i) (v : UInt64) :
    Storage n m (s.set! i (some (.word v))) c homes := by
  refine ⟨by simpa using h.width,h.size,?_⟩
  intro j u got need
  by_cases same : i = j
  · subst j
    obtain ⟨lt,seen⟩ := Array.getElem?_eq_some_iff.mp got
    simp only [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] at lt
    simp [lt] at seen
    exact (dead (need v seen.symm)).elim
  · apply h.paired _ need
    simpa [same] using got

theorem establish (h : Storage params.length m s c) (vac : VacantLocals q k) (short : locals.length ≤ k) :
    Resident params.length (params ++ locals) m (entrySlots q s) (c ++ Array.replicate locals.length none) := by
  have w : s.size = params.length := h.width
  rw [entry_vacant_locals vac]
  refine ⟨?_,by simp [Extent,h.size],?_⟩
  · simpa [Extent,w] using short
  intro i val hit _
  by_cases left : i < params.length
  · rw [Array.getElem?_append_left (by rwa [w])] at hit
    rw [Array.getElem?_append_left (by rwa [h.size])]
    exact h.has hit
  · rw [Array.getElem?_append_right (by rw [w]; omega),Array.getElem?_replicate] at hit
    split at hit <;> cases hit

end Storage
end ViveProofs.Renderer.Views
