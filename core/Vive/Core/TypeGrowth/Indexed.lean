-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth
import Vive.ControlFlow.Components

/-! Relate the first growing cycle to the complete labeled graph. -/
namespace Vive.Core.TypeGrowth

def groups (es : List Edge) := (Vive.ControlFlow.components? (graph (index es) es)).get!
def colors (es : List Edge) := labels (index es).size (groups es)

theorem first?_eq (es : List Edge) : first? es = es.find? (bad (index es) (colors es)) := by
  unfold first?
  split
  · rfl
  rename_i absent
  symm
  refine List.find?_eq_none.mpr ?_
  intro e mem
  have flag : e.grows = false := by
    cases ok : e.grows <;> try rfl
    exact (absent (List.any_eq_true.mpr ⟨e,mem,ok⟩)).elim
  simp [bad,flag]

theorem check_ok (es : List Edge) (report : Edge → String) : check es report = .ok () ↔ first? es = none := by
  unfold check
  cases first? es <;> simp

theorem checked {es} {report : Edge → String} (ok : check es report = .ok ()) : check es = .ok () :=
  (check_ok es why).mpr ((check_ok es report).mp ok)

theorem indexed (es : List Edge) : check es = .ok () ↔ ∀ e ∈ es, bad (index es) (colors es) e = false := by
  simp [check_ok,first?_eq,List.find?_eq_none]

theorem error_iff (report : Edge → String) :
    check es report = .error msg ↔ ∃ e, first? es = some e ∧ report e = msg := by
  unfold check
  cases first? es <;> simp

end Vive.Core.TypeGrowth
