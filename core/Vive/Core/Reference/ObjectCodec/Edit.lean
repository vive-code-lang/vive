-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Path
import Vive.Core.Reference.ObjectCodec.Unique

namespace Vive.Core.Reference.ObjectCodec
open Interleaving.Objects (MemberByte)
variable {item : Value} {kind : Kind} {s t : ObjectShape} {i j : Nat} {left right : ByteArray}

theorem Ordered.before (h : Ordered lo hi ps) (a : ps[i]? = some (s,off)) (b : ps[j]? = some (t,pos)) (lt : i < j) :
    off + s.layout.size ≤ pos := by
  induction ps generalizing lo i j with
  | nil => cases a
  | cons hd tail ih =>
    cases j with
    | zero => omega
    | succ j =>
      change tail[j]? = some (t,pos) at b
      cases i with
      | zero => cases a; exact (h.2.part (List.mem_of_getElem? b)).1
      | succ i => exact ih h.2 (i := i) a b (by omega)

private theorem Ordered.disjoint (h : Ordered lo hi ps) (a : ps[i]? = some (s,u)) (b : ps[j]? = some (t,v))
    (ne : i ≠ j) (x : base+u ≤ pos ∧ pos < base+u+s.layout.size) (y : MemberByte pos t (base+v)) : False := by
  have := y.inside
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have := h.before a b lt; omega
  · have := h.before b a gt; omega

/-- Replace the member selected by a sequence of ordinals. -/
def replace (root : Value) (keys : List Nat) (fresh : Value) : Option Value :=
  match keys, root with
  | [], _ => some fresh
  | i :: path, .record xs => do
    let old ← xs[i]?
    let v ← replace old path fresh
    return .record (xs.set i v)
  | _, _ => none

theorem replace_get (run : replace whole path value = some next) : readFields next path = .ok value := by
  induction path generalizing whole next with
  | nil => cases run; rfl
  | cons i path ih =>
    cases whole <;> try contradiction
    rename_i xs
    simp only [replace, bind, Option.bind_eq_some] at run
    obtain ⟨v, at_, new, edited, end_⟩ := run
    cases end_
    have bound := (List.getElem?_eq_some_iff.mp at_).1
    have updated : (xs.set i new)[i]? = some new := by simp [bound]
    exact (field_lookup updated).trans (ih edited)

/-- Copying the complete representation of a member can write its
    padding. Its sibling values are preserved by the bounds of the
    declared member, including in arrays of aligned records. -/
theorem Image.replaced (prev : Image kind (fetch left) s base (.record xs)) (shape : aligned s)
    (index : (parts s)[i]? = some (t,shift)) (value : Image kind (fetch right) t (base+shift) item)
    (outside : ∀ n, ¬(base+shift ≤ n ∧ n < base+shift+t.layout.size) → right.data[n]? = left.data[n]?) :
    Image kind (fetch right) s base (.record (xs.set i item)) := by
  cases prev
  case scalar => simp [parts] at index
  case fields many size each =>
    refine .fields many (by simpa using size) ?_
    intro c k v pair
    obtain ⟨j, other, val⟩ := paired.mp pair
    by_cases eq : i = j
    · subst j
      cases Option.some.inj (index.symm.trans other)
      have valid : i < xs.length := by rw [size]; exact (List.getElem?_eq_some_iff.mp index).1
      rw [List.getElem?_set, if_pos rfl, if_pos valid] at val
      cases val; exact value
    · rw [List.getElem?_set, if_neg eq] at val
      have changed := each c k v (paired.mpr ⟨_,other,val⟩)
      apply changed.preserved (aligned_part shape (List.mem_of_getElem? other))
      intro pos selected
      exact outside _ (fun old => (geometry shape).2.disjoint index other eq old selected)

private theorem updated (many : composite s) (shape : aligned s) (size : xs.length = (parts s).length)
    (each : ∀ c k v, ((c,k),v) ∈ (parts s).zip xs → Image kind (fetch left) c (base+k) v)
    (index : (parts s)[i]? = some (t,shift)) (patch : Update kind t (base+shift) item left right) :
    Update kind s base (.record (xs.set i item)) left right := by
  have hit := List.mem_of_getElem? index
  refine ⟨Image.replaced (.fields many size each) shape index patch.image ?_,fun n away => patch.frame n (fun h => away (member shape hit h))⟩
  intro n h
  exact patch.frame _ (fun b => h b.inside)

/-- Editing a member updates precisely the selected subvalue in the
    complete logical object. Other members retain their original bytes. -/
theorem Path.edit (p : Path s ids t k) (shape : aligned s) (old : Image kind (fetch left) s base original)
    (patch : Update kind t (base+k) fresh left right) :
    ∃ result, replace original ids fresh = some result ∧ Update kind s base result left right := by
  induction p generalizing base original with
  | root => exact ⟨fresh, rfl, patch⟩
  | @step s i child off _ _ _ index _ ih =>
    cases old with
    | scalar => simp [parts] at index
    | @fields _ xs _ many len fields =>
      have valid : i < xs.length := len ▸ (List.getElem?_eq_some_iff.mp index).1
      have pos := getElem?_pos xs i valid
      have from_ := fields child off _ (paired.mpr ⟨i,index,pos⟩)
      obtain ⟨new, edit, update⟩ := ih (aligned_part shape (List.mem_of_getElem? index)) from_ (by simpa [Nat.add_assoc] using patch)
      exact ⟨.record (xs.set i new), by simp [replace, pos, edit], updated many shape len fields index update⟩

theorem Update.raw (edit : Update Scalar s pos v left right) : Update Pattern s pos v left right :=
  ⟨edit.image.raw, edit.frame⟩

/-- A projected store has the same bytes as storing the logical
    replacement into the original whole object. -/
theorem Path.patch (p : Path s ids t shift) (shape : aligned s) (fit : base+s.layout.size ≤ left.size)
    (source : Stored left s base original) (fresh : Writable t item) :
    let after := writeObject t left (base+shift) item
    ∃ result, replace original ids item = some result ∧
      writeObject s left base result = after ∧ readObject s after base = normalize s result := by
  obtain ⟨child, room⟩ := p.form shape
  have size : (base+shift) + t.layout.size ≤ left.size := by omega
  obtain ⟨x, eq, edit⟩ := p.edit shape source.raw (pattern_write child fresh size)
  have can : Writable s x := edit.image.forget 0
  exact ⟨x, eq, (encode_iff shape can fit).mpr edit, edit.image.value⟩

/-- If the new value is representable, rereading the parent yields
    the old value with just the selected child replaced. -/
theorem Path.replaced (p : Path s ids t shift) (shape : aligned s) (fit : base+s.layout.size ≤ left.size)
    (source : Stored left s base original) (fresh : Representable t item) :
    let after := writeObject t left (base+shift) item
    ∃ result, replace original ids item = some result ∧
      writeObject s left base result = after ∧ readObject s after base = some result := by
  obtain ⟨child, room⟩ := p.form shape
  have size : (base+shift) + t.layout.size ≤ left.size := by omega
  obtain ⟨x, eq, edit⟩ := p.edit shape source (write child fresh size)
  have can : Writable s x := edit.image.raw.forget 0
  exact ⟨x, eq, (encode_iff shape can fit).mpr edit.raw, Stored.decoded edit.image⟩

end Vive.Core.Reference.ObjectCodec
