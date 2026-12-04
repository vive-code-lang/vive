-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Boundary.Model

/-! Every published part is nonempty. Its remaining interval and
    returned interval meet at the cut and together cover exactly
    the original window. -/
namespace Vive.Core.Reference.Library.Collection

namespace Boundary

variable (w : Window)
@[simp] theorem Slice.all_valid (s : Slice) : s.all.valid := ⟨Nat.zero_le _,Nat.le_refl _⟩
theorem limit_le (m back) : limit m back ≤ 1 := by unfold limit; split <;> omega
@[simp] theorem initial (m back) : target m back (first m back) = 1 := by
  have := limit_le m back
  simp only [target,first]; omega
theorem start (nonempty : 0<w.length) (m back) : w.point m back (first m back) := by
  refine ⟨nonempty,?_,by simp,by simp [first]⟩
  simp only [first]; omega
variable {w : Window} {m : Mode} {back : Bool} {p : Point}
theorem Window.step (ok : w.point m back p) (asked : w.pending p) (x : UInt64) :
    w.point m back (answer m back p x) := by
  have lim := limit_le m back
  simp [pending] at asked
  unfold answer point target at *
  split <;> simp <;> omega
theorem Window.complete (ok : w.point m back p) (done : w.pending p=false) :
    0<p.size ∧ p.size≤w.length := by
  by_cases h : p.hit
  · exact ⟨ok.2.2.2 h,ok.2.1⟩
  · simp [pending,h] at done; exact ⟨by have := ok.1; omega,ok.2.1⟩

def Covers (a b w : Window) :=
  a.source=w.source ∧ b.source=w.source ∧ a.valid ∧ b.valid ∧ a.low=w.low ∧ a.high=b.low ∧ b.high=w.high
theorem Window.partition (v : w.valid) (h : n ≤ w.length) (back : Bool) :
    let part := w.piece back n
    let rest := w.tail back n
    part.length=n ∧ rest.length=w.length-n ∧ (if back then Covers rest part w else Covers part rest w) := by
  cases back <;> simp [piece,tail,Covers,valid,length] at * <;> omega
theorem Window.tail_valid (v : w.valid) (h : n≤w.length) (back : Bool) : (w.tail back n).valid := by
  cases back
  · exact (Window.partition v h false).2.2.2.2.2.1
  · exact (Window.partition v h true).2.2.2.2.1

/-- Every observation is at an in-bounds resident of the original window. -/
theorem Window.observed (v : w.valid) (ok : w.point m back p) (ask_ : w.pending p) :
    let i := w.at_ back (target m back p)
    w.low < i ∧ i ≤ w.high ∧ (m=.adjacent → i < w.high) := by
  cases m <;> cases back <;> simp [pending,point,valid,length,limit,at_,target] at * <;> omega
end Boundary

end Vive.Core.Reference.Library.Collection
