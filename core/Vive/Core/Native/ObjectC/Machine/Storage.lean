-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Addresses
import Vive.Core.Native.ObjectC.Machine.Declarations
import Vive.Core.Native.ObjectC.Machine.Packed

namespace Vive.Core.Native.ObjectC.Machine
open Reference Reference.ObjectCodec
open C.Objects (Storage View)
open C.Objects.Machine (Datum Bases ctype)
abbrev Cells := C.Objects.Machine.Slots

/-- The pointer denotes its live element extent in a representable
    allocation. Bases support the alignments required by this
    worker's syntactic window openings. -/
structure Live (alignments : Requirements) (base : Bases) (m : Memory) (d : View) (stride : Nat) (readonly : Bool := false) : Prop where
  resident : Resident m d stride
  span : (base d.region).toNat + m.regions[d.region]!.size ≤ 2^64
  alignment : ∀ n ∈ alignments.align, (base d.region).toNat % n = 0
  protectedRegion : alignments.borrowed.contains d.region = readonly

theorem Live.derived (h : Live alignments base m d stride ro) (same : next.region = d.region)
    (valid : Interleaving.valid m ((logical next).extent width)) :
    Live alignments base m next width ro :=
  ⟨⟨valid,by rw [same]; exact h.resident.extent⟩,by rw [same]; exact h.span,by rw [same]; exact h.alignment,by rw [same]; exact h.protectedRegion⟩

theorem Live.after (h : Live alignments base m d stride ro) : Live alignments base (rewritten t m v i val) d stride ro :=
  ⟨h.resident.edited,by rw [stored_extent (show d.region < m.regions.size from h.resident.valid.1)]; exact h.span,h.alignment,h.protectedRegion⟩

theorem word_cast (n : UInt64) : intWord n.toNat = n := by
  have := intWord_nat (n.toNat : Int)
  have := UInt64.toNat_lt n
  apply UInt64.toNat_inj.mp
  omega

theorem convert_word (n : UInt64) : C.Scalar.CType.u64.convert (n.toNat : Int) = n.toNat := by
  have := UInt64.toNat_lt n
  change (n.toNat : Int) % (2^64) = n.toNat
  omega

theorem wide_word (x : UInt64) : Normal wide x := by
  change intWord (C.Scalar.CType.u64.convert x.toNat) = x
  rw [convert_word,word_cast]

/-- The live entries of the physical slice encode the selected
    logical interval. The model retains the underlying array, so
    nested ranges agree at each matching pair of indices. -/
structure Segment (t : ObjectShape) (p : C.Objects.Machine.Loan) (xs : Subarray Value) : Prop where
  length : p.length = xs.size
  bound : sized t p.length
  fits : p.off + p.length*t.layout.size ≤ p.captured.size
  members : ∀ i, i < p.length → ∃ val, xs[i]? = some val ∧ Packed p.captured t (p.off+i*t.layout.size) val

/-- Descriptor forms of slices over an allocation in the caller's
    table, and element pointers derived from them. The incoming
    worker invariant also tracks their values in that allocation. -/
inductive External : Bool → Value → Datum → Prop where
  | range {xs : Subarray Value} (len : d.length.toNat = xs.size) :
      External false (.slice xs.array xs.start xs.stop) (.descriptor d)
  | empty {xs : Subarray Value} (len : xs.size = 0) : External false (.slice xs.array xs.start xs.stop) .emptySlice
  | element (one : d.length = 1) : External true (.reference v) (.descriptor d)

theorem External.discard (h : External ptr v x) : release v m = m := by cases h <;> simp [release]

/-- The ordered scalar values of an ordinary C struct. -/
inductive WordFields : List Value → List Datum → Prop where
  | nil : WordFields [] []
  | cons (value : Carrier v b) (tail : WordFields vs ds) : WordFields (v :: vs) (.number b :: ds)

theorem WordFields.discard (h : WordFields vs ds) : release (.record vs) m = m := by
  rw [release]
  induction h with
  | nil => rfl
  | cons v _ ih => cases v <;> simp [ih, release]

/-- Values represented in an actual C declaration. The physical
    integer is normalized to its declared signed or unsigned type.
    Descriptor strides are measured in bytes. -/
inductive Holds (as : Requirements) (base : Bases) (m : Memory) : Kind → Value → Datum → Prop where
  | number (value : Carrier v bits) (stored : Normal k bits) : Holds as base m (.number k) v (.number bits)
  | view (live : Live as base m d stride) : Holds as base m (.view stride) (.byteView (logical d)) (.descriptor d)

  | external {t : ObjectShape} {xs : Subarray Value} (live : Live as base m d t.layout.size true)
      (origin : d.region = i) (start : d.start = 0) (length : d.length.toNat = xs.size)
      (fields : ∀ j, j < xs.size → ∃ v, xs[j]? = some v ∧
        Packed m.regions[d.region]! t (address t (logical d) j) v) :
      Holds as base m (.external i t) (.slice xs.array xs.start xs.stop) (.descriptor d)
  | «section» {t : ObjectShape} {xs : Subarray Value} (live : Live as base m d t.layout.size true)
      (length : d.length.toNat = xs.size)
      (fields : ∀ j, j < xs.size → ∃ v, xs[j]? = some v ∧
        Packed m.regions[d.region]! t (address t (logical d) j) v) :
      Holds as base m (.section t) (.slice xs.array xs.start xs.stop) (.descriptor d)
  | sectionEmpty {xs : Subarray Value} (nil : xs.size = 0) :
      Holds as base m (.section t) (.slice xs.array xs.start xs.stop) .emptySlice
  | element {d : View} {t : ObjectShape} (protectedRegion : as.borrowed.contains d.region)
      (region : m.regions[d.region]? = some data) (one : d.length = 1)
      (fit : d.start.toNat+t.layout.size ≤ data.size) (fields : Packed data t d.start.toNat v)
      (start : ∀ i ∈ origin, d.region = i ∧ d.start = 0) :
      Holds as base m (.element t origin) (.reference v) (.descriptor d)
  | incoming (e : External ptr v d) : Holds as base m (.incoming shape ptr) v d
  | packed {t : ObjectShape} {data : ByteArray} (width : data.size = t.layout.size) (form : Packed data t 0 v) :
      Holds as base m (.object t) v (.inline data)
  | empty {xs : Subarray Value} (nil : xs.size = 0) : Holds as base m (.slice t) (.slice xs.array xs.start xs.stop) .emptySlice
  | slice (image : Segment t p xs) (nonempty : p.length ≠ 0) : Holds as base m (.slice t) (.slice xs.array xs.start xs.stop) (.loan p)
  | words (members : WordFields xs items) (len : items.length = n) :
      Holds as base m (.words n) (.record xs) (.array items)
  | loan {t : ObjectShape} {l : C.Objects.Machine.Loan} (extent : l.off+t.layout.size ≤ l.captured.size) (form : Packed l.captured t l.off v) :
      Holds as base m (.reference t) (.reference v) (.loan l)

/-- The physical frame may end before the logical frame. The group
    tracks partitioned object members and discarded words separately. -/
structure Store (n count : Nat) (ctx : Scope) (bases : Bases) (m : Memory) (s : Slots) (c : Cells) : Prop where
  width : s.size = count
  size : c.size = n
  fits : n ≤ count
  has : ∀ {i : Nat} {v}, i < n → s[i]? = some (some v) →
    ∃ u, c[i]? = some (some u) ∧ Holds ctx.alignments bases m (ctx.kind i) v u

abbrev InitialCells (n : Nat) := Store n n
abbrev Match (ctx : Scope) := Store ctx.vars.length ctx.kinds.size ctx

namespace Store
variable {n i count : Nat} {ctx : Scope} {bases : Bases} {m : Memory} {c : Cells} {s : Slots}

theorem preserved (h : Store n count ctx bases m s c)
    (live : ∀ {d w ro}, Live ctx.alignments bases m d w ro → Live ctx.alignments bases' m' d w ro)
    (fixed : ∀ {i}, ctx.alignments.borrowed.contains i → m'.regions[i]? = m.regions[i]?) :
    Store n count ctx bases' m' s c := by
  refine ⟨h.width,h.size,h.fits,?_⟩
  intro i item bound hit
  obtain ⟨u,loc,stored⟩ := h.has bound hit
  refine ⟨u,loc,?_⟩
  generalize ctx.kind i = k at stored ⊢
  cases stored with
  | number v w => exact .number v w
  | words items len => exact .words items len
  | view d => exact .view (live d)
  | external d origin start length fields =>
    apply Holds.external (live d) origin start length
    simpa only [getElem!_def,fixed d.protectedRegion] using fields
  | «section» d length fields =>
    apply Holds.section (live d) length
    simpa only [getElem!_def,fixed d.protectedRegion] using fields
  | sectionEmpty z => exact .sectionEmpty z
  | element held region one fit fields start =>
    exact .element held ((fixed held).trans region) one fit fields start
  | incoming e => exact .incoming e
  | packed width w => exact .packed width w
  | empty z => exact .empty z
  | slice h live => exact .slice h live
  | loan extent w => exact .loan extent w

theorem after (safe : v.region.stored?.any ctx.alignments.borrowed.contains = false) (h : Store n count ctx bases m s c) : Store n count ctx bases (rewritten t m v j x) s c := by
  apply h.preserved (fun d => d.after)
  intro k held
  cases key : v.region with
  | immutable _ => simp [rewritten,key,ByteRegion.set]
  | stored id =>
    have ne : id ≠ k := by rintro rfl; simp_all [ByteRegion.stored?]
    simp [rewritten,key,ByteRegion.set,ne]

theorem updated (h : Store n count ctx bases m s c) (bound : i < n) (item : Holds ctx.alignments bases m (ctx.kind i) x y) :
    Store n count ctx bases m (s.set! i (some x)) (c.set! i (some y)) := by
  refine ⟨by simp [h.width],by simp [h.size],h.fits,?_⟩
  intro j value inside hit
  by_cases eq : i = j
  · subst j
    simp [Nat.lt_of_lt_of_le bound h.fits,h.width] at hit
    subst value
    exact ⟨_,by simp [bound,h.size],item⟩
  · simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne eq] at hit ⊢
    exact h.has inside hit

theorem clear (h : Store n count ctx bases m s c) (i : Nat) : Store n count ctx bases m (s.set! i none) c := by
  refine ⟨by simp [h.width],h.size,h.fits,?_⟩
  intro j value inside hit
  by_cases eq : i = j
  · subst j
    have bound : i < s.size := by simpa using (Array.getElem?_eq_some_iff.mp hit).1
    simp [bound] at hit
  · exact h.has inside (by simpa [eq] using hit)

theorem retire (h : Store n count ctx bases m s c) (xs : List Nat) :
    Store n count ctx bases m (xs.foldl (fun slots i => slots.set! i none) s) c := by
  induction xs generalizing s with
  | nil => exact h
  | cons i xs ih => exact ih (h.clear i)

theorem enter (h : InitialCells n ctx bases m s c) (layout : VacantLocals q count) (extra : k ≤ count) :
    Store (n+k) (n+count) ctx bases m (entrySlots q s) (c ++ Array.replicate k none) := by
  rw [entry_vacant_locals layout]
  refine ⟨by simp [h.width],by simp [h.size],by omega,?_⟩
  intro i val _ hit
  by_cases arg : i < n
  · rw [Array.getElem?_append_left (by rwa [h.width])] at hit
    rw [Array.getElem?_append_left (by rwa [h.size])]
    exact h.has arg hit
  · rw [Array.getElem?_append_right (by rw [h.width]; omega),Array.getElem?_replicate] at hit
    split at hit <;> cases hit

theorem frame {q : CheckedProc} {w : C.Objects.Machine.Code}
    (h : InitialCells w.worker.params.length ctx bases m s c) (made : Machine.layout q w)
    (vars : ctx.vars = w.worker.vars) (size : ctx.kinds.size = q.decl.slots.length) :
    Match ctx bases m (entrySlots q s) (c ++ Array.replicate w.worker.locals.length none) := by
  have cells := h.enter made.2.2.1 made.2.2.2.2.2
  simpa only [Match,vars,size,C.Scalar.Worker.vars,Proc.slots,List.length_append,made.2.1] using cells

theorem live (h : Store n count ctx bases m s c) (bound : i < n) (present : liveAt s i = .ok value) :
    ∃ u, c[i]? = some (some u) ∧ Holds ctx.alignments bases m (ctx.kind i) value u := by
  apply h.has bound
  unfold liveAt at present
  split at present
  · rename_i got
    cases present
    cases x : s[i]? <;> simp_all
  · cases present

theorem release (h : Store n count ctx bases m s c) (bound : i < n) (present : liveAt s i = .ok value) : Reference.release value m = m := by
  obtain ⟨_,_,holds⟩ := h.live bound present
  generalize ctx.kind i = k at holds
  cases holds with
  | external | element | «section» | sectionEmpty | view | loan | slice | empty => simp [Reference.release]
  | incoming e => exact e.discard
  | packed _ w => exact w.discard
  | words members _ => exact members.discard
  | number val _ => cases val <;> simp [Reference.release]

end Store

end Vive.Core.Native.ObjectC.Machine
