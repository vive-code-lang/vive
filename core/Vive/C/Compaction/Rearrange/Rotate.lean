-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Rearrange.Guards
import Vive.Core.Reference.Library.Rearrange.Rotate

namespace Vive.C.Compaction.Rearrange
open Core.Reference.Library.Rearrange (between rotated width partition)
variable {s : State α} {b : Buffer α}

abbrev labels := Core.Reference.Library.Rearrange.Rotate.labels

theorem Rotation.blocks (h : Rotation lookup w e) (pre a d post : List α)
    (model : b.Models cap (pre++a++d++post).toArray) (len : b.len < UInt64.size)
    (input : Triple s b pre.length (pre.length+a.length) (pre.length+a.length+d.length)) :
    ∃ t, Publishes w lookup w.entry s true (labels a.length d.length) t ∧
      t.Models cap (pre++d++a++post).toArray ∧ Frame pre.length (pre.length+a.length+d.length) b t := by
  let i := pre.length
  let k := i+a.length
  let j := k+d.length
  have end_ : j ≤ b.len := by rw [model.size]; simp [i,k,j]; omega
  have fit : Widths b.len i k j := by dsimp only [i,j,k] at *; constructor <;> omega
  have good : valid b.len i k j := by dsimp only [i,j,k,valid] at *; omega
  by_cases first : a.length = 0
  · have go := h.skip input fit good (.inl (by simp [first]))
    refine ⟨b,by simpa [labels,Core.Reference.Library.Rearrange.Rotate.labels,first] using go,?_,.refl _⟩
    simpa [List.length_eq_zero_iff.mp first] using model
  by_cases last : d.length = 0
  · have go := h.skip input fit good (.inr (by simp [last]))
    refine ⟨b,by simpa [labels,Core.Reference.Library.Rearrange.Rotate.labels,first,last] using go,?_,.refl _⟩
    simpa [List.length_eq_zero_iff.mp last] using model
  obtain ⟨t,tail,rest⟩ := h.calls pre a d post model len input.inspected
  rw [labels,Core.Reference.Library.Rearrange.Rotate.labels,if_neg first,if_neg last]
  exact ⟨t,h.enter input fit good (by omega) (by omega) tail,rest⟩

theorem Rotation.accepts (h : Rotation lookup w e) (input : Triple s b i k j)
    (model : b.Models cap xs.toArray) (bounds : valid xs.length i k j) (len : b.len < UInt64.size) :
    ∃ t, Publishes w lookup w.entry s true (labels (k-i) (j-k)) t ∧
      t.Models cap (rotated xs i k j).toArray ∧ Frame i j b t := by
  let pre := xs.take i
  let a := between xs i k
  let d := between xs k j
  let post := xs.drop j
  obtain ⟨ik,kj,stop⟩ := bounds
  have one : a.length = k-i := width xs (by omega)
  have two : d.length = j-k := width xs stop
  have first : pre.length = i := by simp only [pre,List.length_take]; omega
  have splitAt : pre.length+a.length = k := by omega
  have last : pre.length+a.length+d.length = j := by omega
  have layout : b.Models cap (pre++a++d++post).toArray := by rw [partition xs ik kj]; exact model
  obtain ⟨t,proof⟩ := h.blocks pre a d post layout len (by rw [last,splitAt,first]; exact input)
  rw [last,first,one,two] at proof
  exact ⟨t,proof⟩

end Vive.C.Compaction.Rearrange
