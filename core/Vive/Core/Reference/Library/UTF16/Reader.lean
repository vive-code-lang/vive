-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF16.Frame

/-! The selected encoder either emits its held low surrogate,
    converts a complete scalar, or refuses at exhaustion. -/
namespace Vive.Core.Reference.Library.UTF16

open Collection (Contract interpret refuse)
open Collection.Stages (eval finish)
variable (s : Cursor)
private theorem produce (hit : s.item=some x) (h : s.packet x d) :
    eval s.env Plan.args (Plan.result d)=s.spec := by
  change Adapter.Call.mk (interpret s.env Plan.args) s.chars.text.mem s.chars.text.policy 0 true
    (interpret s.env (Plan.fields d.pos d.spare (term d.value))) s.chars.text.mem=_
  rw [s.input,s.output _ h]; simp [Cursor.spec,hit]
private theorem reject (miss : s.item=none ∧ s.step=s) : eval s.env Plan.args (refuse Plan.args)=s.spec := by
  change Adapter.Call.mk (interpret s.env Plan.args) s.chars.text.mem s.chars.text.policy 0 false
    (interpret s.env Plan.args) s.chars.text.mem=_
  rw [s.input]; simp [Cursor.spec,miss]
private def selected := if s.spare=0 then
  if s.chars.lo<s.chars.hi then finish Plan.first Plan.result else refuse Plan.args
  else finish Plan.after Plan.result
private theorem plan : Plan.read.spec s.env=eval s.env Plan.args (selected s) := by
  unfold Plan.read eval Contract.spec Contract.answer
  simp only [Adapter.Diagram.eval,Collection.Laws.lt,Collection.Laws.eq,s.left,s.right,s.held_,Collection.Laws.atZero,decide_eq_true_eq,selected]
  split <;> first | rfl | split <;> rfl
theorem equivalent : Plan.read.spec s.env=s.spec := by
  rw [plan,selected]
  by_cases spare : s.spare=0
  · rw [if_pos spare]
    cases got : s.chars.item false
    · rw [if_neg (by rw [s.chars.idle got]; exact Nat.lt_irrefl _)]
      exact reject s (s.miss spare got)
    · rw [if_pos (s.chars.live got)]
      exact (s.arrives spare got).publish (fun _ h => produce s (s.found spare got).1 h)
  · rw [if_neg spare]
    exact (s.second spare).publish (fun _ h => produce s (s.spare_ spare).1 h)
def read? := Collection.Reachable.certifyTrips? 3 Plan.read Cursor.env Cursor.spec equivalent (fun _ => rfl)

end Vive.Core.Reference.Library.UTF16
