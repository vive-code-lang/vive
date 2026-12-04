-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Solo

/-!
# First change that a creation decision can make on a solo path

Preliminary C statements, requests and waiting turns are independent
of the pthread decision. The first difference opens a scope on the
successful path. Both states at that fork still lack a worker report.
-/
namespace Vive.C.Service.Body.Scheduling

namespace Solo

def Open (s t : State) := ¬s.1.Alone ∧ ∀ n, result n s = result n t

private inductive Related : Option Turn → Option Turn → Prop where
  | same : Related a a
  | launched (h : Open s t) : Related (some (.move s)) (some (.move t))

private theorem spawned (a : Active) (site : Fork) :
    Related ((launch a site true g).map Turn.move) ((launch a site b g).map Turn.move) := by
  cases b
  · unfold launch
    cases capture a site.right.call with
    | none => exact .same
    | some r =>
      cases mode : site.mode <;> simp only [mode] <;> exact .launched ⟨id,fun _ => rfl⟩
  · exact .same

private theorem transferAt_eq :
    Related ((transferAt g defs true a op).run cfg) ((transferAt g defs b a op).run cfg) := by
  unfold transferAt
  split <;> first | exact .same | exact spawned _ _

private theorem label_eq :
    Related ((label g defs true a block).run cfg) ((label g defs b a block).run cfg) := by
  unfold label
  split
  · exact .same
  · split <;> first | exact .same | exact transferAt_eq

private theorem active_eq :
    Related ((active g defs true a).run cfg) ((active g defs b a).run cfg) := by
  unfold active
  split <;> first | exact .same | exact label_eq

private theorem single {task : Task} (alone : task.Alone) :
    Related ((visit defs i true w task).run cfg) ((visit defs j b w task).run cfg) := by
  cases task <;> first | exact .same | contradiction | exact active_eq | exact label_eq

theorem turn {s : State} (alone : s.1.Alone) :
    (step defs i true s).run cfg = (step defs j b s).run cfg ∨
      ∃ x y, (step defs i true s).run cfg = some x ∧ (step defs j b s).run cfg = some y ∧ Open x y := by
  have h := single (defs := defs) (cfg := cfg) (i := i) (j := j) (b := b) (w := s.2) alone
  simp only [step,Effect.run_map]
  generalize (visit defs i true s.2 s.1).run cfg = u at h ⊢
  generalize (visit defs j b s.2 s.1).run cfg = v at h ⊢
  cases h with
  | same => exact .inl rfl
  | launched h => exact .inr ⟨_,_,rfl,rfl,h⟩

end Solo

end Vive.C.Service.Body.Scheduling
