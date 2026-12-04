-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Boundary.Partition

/-! Choosing the end adaptively on each turn still yields the same
    maximal groups in source order. Publication removes a positive
    number of residents at each successful turn. -/
namespace Vive.Core.Reference.Library.Collection

namespace Boundary

abbrev Direction := Window → Bool
def place (back : Bool) (a : Endpoints) (xs : List Endpoints) := if back then xs++[a] else a::xs
inductive History (m : Mode) (f : Judge) (d : Direction) : Window → List Endpoints → Prop where
  | empty : w.length=0 → History m f d w []
  | turn : 0<w.length → Turn w m (d w) f n → History m f d (w.tail (d w) n) xs →
      History m f d w (place (d w) (w.piece (d w) n).ends xs)
theorem exists_history (m : Mode) (f : Judge) (d : Direction) (w : Window) (v : w.valid) :
    ∃ xs,History m f d w xs := by
  by_cases eq : w.length=0
  · exact ⟨[],.empty eq⟩
  have live : 0<w.length := by omega
  obtain ⟨n,h⟩ := exists_walk w m (d w) f (first m (d w))
  have best := Turn.nearest h live
  obtain ⟨xs,tail⟩ := exists_history m f d (w.tail (d w) n) (Window.tail_valid v best.bound _)
  exact ⟨_,.turn live h tail⟩
termination_by w.length
decreasing_by have := best.positive; rw [(Window.partition v best.bound _).2.1]; omega

variable {w : Window} {m : Mode} {f : Judge} {d : Direction}
def Window.segments (w : Window) (m : Mode) (f : Judge) := Segments (w.source.edge m f) w.low w.high
private theorem assemble (s : Segment (w.source.edge m f) (w.piece b n).low (w.piece b n).high)
    (rest : (w.tail b n).segments m f xs) :
    w.segments m f (place b (w.piece b n).ends xs) := by
  cases b
  · exact Segments.cons s rest
  · exact Segments.append rest (.cons s (.nil _))
theorem History.segments (h : History m f d w xs) (v : w.valid) (ok : w.anchored m f) : w.segments m f xs := by
  induction h with
  | @empty w eq =>
    have e : w.low=w.high := by unfold Window.length at eq; have := v.1; omega
    unfold Window.segments; rw [e]; exact .nil _
  | turn live turn _ ih =>
    have best := turn.nearest live
    exact assemble (best.segment v ok) (ih (Window.tail_valid v best.bound _) (best.tail_anchor v ok))
theorem History.independent {s : Slice} (h : History m f d s.all xs) (g : History m f other s.all ys) : xs=ys :=
  Segments.unique (h.segments s.all_valid s.anchored) (g.segments s.all_valid s.anchored)
end Boundary

end Vive.Core.Reference.Library.Collection
