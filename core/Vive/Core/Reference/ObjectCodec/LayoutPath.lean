-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Layout

namespace Vive.Core.Reference.ObjectCodec
section
variable {s child : ObjectShape} {shift : Nat}

theorem paired {xs : List α} {ys : List β} : (a,b) ∈ xs.zip ys ↔ ∃ i : Nat, xs[i]? = some a ∧ ys[i]? = some b := by
  constructor
  · intro hit
    obtain ⟨i, bound, get⟩ := List.getElem_of_mem hit
    rw [List.getElem_zip, Prod.mk.injEq] at get
    exact ⟨i, List.getElem?_eq_some_iff.mpr ⟨_,get.1⟩, List.getElem?_eq_some_iff.mpr ⟨_,get.2⟩⟩
  · rintro ⟨i, x, y⟩
    obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.mp x
    obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.mp y
    have from_ := List.getElem_mem (l := xs.zip ys) (show i < (xs.zip ys).length by rw [List.length_zip]; omega)
    simpa only [List.getElem_zip] using from_

theorem product_parts (a : Nat) (fs : List ObjectShape) : parts (.product a fs) =
    (fs.attach.zip (ObjectShape.product a fs).layout.offsets).map (Prod.map Subtype.val id) := by
  rw [parts, ← List.zip_map_left]
  simp

theorem smaller (h : (child, shift) ∈ parts s) : sizeOf child < sizeOf s := by
  cases s with
  | scalar => cases h
  | array n e =>
    obtain ⟨_, _, eq⟩ := List.mem_map.mp h
    cases (Prod.mk.inj eq).1
    simp; omega
  | product a fs =>
    have := List.sizeOf_lt_of_mem (List.of_mem_zip h).1
    simp; omega

theorem aligned_part (ok : aligned s) (h : (child, shift) ∈ parts s) : aligned child := by
  cases s with
  | scalar => cases h
  | array n e =>
    obtain ⟨_, _, eq⟩ := List.mem_map.mp h
    cases (Prod.mk.inj eq).1
    simpa only [aligned] using ok
  | product a fs =>
    simp only [aligned, Bool.and_eq_true, List.all_eq_true] at ok
    exact ok.2 ⟨_, (List.of_mem_zip h).1⟩ (by simp)

theorem ordered_part (ok : ordered s) (h : (child, shift) ∈ parts s) : ordered child := by
  cases s with
  | scalar => cases h
  | array n e =>
    obtain ⟨_, _, eq⟩ := List.mem_map.mp h
    cases (Prod.mk.inj eq).1
    simpa only [ordered] using ok
  | product a fs =>
    simp only [ordered, Bool.and_eq_true, List.all_eq_true] at ok
    exact ok.2 ⟨_, (List.of_mem_zip h).1⟩ (by simp)

end

/-- Follow declaration-order positions through records and arrays.
    The accumulated offset is relative to the original object. -/
inductive Path : ObjectShape → List Nat → ObjectShape → Nat → Prop
  | root : Path s [] s 0
  | step (field : (parts s)[i]? = some (child, k)) (tail : Path child ids target shift) :
      Path s (i :: ids) target (k + shift)

variable {s t u : ObjectShape} {i : Nat}

theorem Path.then (p : Path s ids t a) (q : Path t js u b) : Path s (ids ++ js) u (a+b) := by
  induction p with
  | root => simpa using q
  | step hit _ ih => simpa [Nat.add_assoc] using Path.step hit (ih q)

theorem Path.form (p : Path s ids t off) (ok : aligned s) : aligned t ∧ off + t.layout.size ≤ s.layout.size := by
  induction p with
  | root => exact ⟨ok, by simp⟩
  | step hit _ ih =>
    have mem := List.mem_of_getElem? hit
    obtain ⟨shape, inner⟩ := ih (aligned_part ok mem)
    have outer := ((geometry ok).2.part mem).2
    exact ⟨shape, by omega⟩

theorem Path.item (h : i < n) : Path (.array n s) [i] s (i*s.layout.size) := by
  have hit : (parts (.array n s))[i]? = some (s,i*s.layout.size) := by simp [parts, h]
  exact .step hit .root

end Vive.Core.Reference.ObjectCodec
