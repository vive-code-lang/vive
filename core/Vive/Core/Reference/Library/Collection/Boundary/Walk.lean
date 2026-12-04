-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Boundary.Window

/-! A probe history finishes at the nearest accepted boundary. The
    decision can depend on the position and the observed residents. -/
namespace Vive.Core.Reference.Library.Collection

namespace Boundary

abbrev Judge := Nat → Group → UInt64
def Slice.cut (s : Slice) (m : Mode) (f : Judge) (i : Nat) := stopped m (f i (s.observations m i))
def Window.reply (w : Window) (m : Mode) (back : Bool) (f : Judge) (p : Point) :=
  f (w.at_ back (target m back p)) (w.observe m back p)
def Window.next (w : Window) (m : Mode) (back : Bool) (f : Judge) (p : Point) :=
  answer m back p (w.reply m back f p)
def Window.cuts (w : Window) (m : Mode) (back : Bool) (f : Judge) (n : Nat) := w.source.cut m f (w.at_ back n)

variable {w : Window} {m : Mode} {back : Bool} {f : Judge} {p : Point}
theorem Window.next_eq :
    w.next m back f p = if w.cuts m back f (target m back p)
      then ⟨target m back p,true⟩ else ⟨p.size+1,false⟩ := rfl

inductive Walk (w : Window) (m : Mode) (back : Bool) (f : Judge) : Point → Nat → Prop where
  | done {p : Point} : w.pending p=false → Walk w m back f p p.size
  | more {p : Point} : w.pending p → Walk w m back f (w.next m back f p) n → Walk w m back f p n
def Turn (w : Window) (m : Mode) (back : Bool) (f : Judge) (n : Nat) := Walk w m back f (first m back) n

theorem exists_walk (w : Window) (m : Mode) (back : Bool) (f : Judge) (p : Point) :
    ∃ n, Walk w m back f p n := by
  by_cases active : w.pending p
  · by_cases cut : w.cuts m back f (target m back p)
    · refine ⟨(w.next m back f p).size,.more active (.done ?_)⟩
      simp [Window.next_eq,cut,Window.pending]
    · obtain ⟨n,more⟩ := exists_walk w m back f (w.next m back f p)
      exact ⟨n,.more active more⟩
  · exact ⟨p.size,.done (Bool.eq_false_iff.mpr active)⟩
termination_by w.length-p.size
decreasing_by simp [Window.next_eq,cut,Window.pending] at *; omega

structure Nearest (w : Window) (m : Mode) (back : Bool) (f : Judge) (n : Nat) : Prop where
  positive : 0<n
  bound : n≤w.length
  hit : n<w.length → w.cuts m back f n
  before : ∀ k, 0<k → k<n → w.cuts m back f k=false

/-- Everything before the next candidate cut has already been visited. -/
private structure Prior (w : Window) (m : Mode) (back : Bool) (f : Judge) (p : Point) : Prop where
  hit : p.hit → w.cuts m back f p.size
  before : ∀ k, 0<k → k<(if p.hit then p.size else target m back p) → w.cuts m back f k=false

private theorem prior_n (h : Prior w m back f p) (active : w.pending p) : Prior w m back f (w.next m back f p) := by
  simp [Window.pending] at active
  have prior : ∀ k, 0<k → k<target m back p → w.cuts m back f k=false := by
    simpa [active.1] using h.before
  rw [Window.next_eq]
  split
  · exact ⟨fun _ => by assumption,prior⟩
  · rename_i miss
    refine ⟨by simp,?_⟩
    intro k pos small
    simp [target] at small
    by_cases same : k=target m back p
    · rw [same]; exact Bool.eq_false_iff.mpr miss
    · exact prior k pos (by unfold target at *; omega)

private theorem nearest (path : Walk w m back f p n) (v : w.point m back p) (h : Prior w m back f p) :
    Nearest w m back f n := by
  induction path with
  | @done p done =>
    obtain ⟨positive,bound⟩ := Window.complete v done
    refine ⟨positive,bound,fun short => h.hit ?_,fun k pos lt => h.before k pos ?_⟩
    · simpa [Window.pending,short] using done
    · split <;> simp_all [target] <;> omega
  | more active _ ih => exact ih (Window.step v active _) (prior_n h active)

theorem Turn.nearest (h : Turn w m back f n) (live : 0<w.length) : Nearest w m back f n :=
  Boundary.nearest h (start _ live ..) ⟨by simp [first],by
    intro k pos lt; change k<target m back (first m back) at lt; rw [initial] at lt; omega⟩
end Boundary

end Vive.Core.Reference.Library.Collection
