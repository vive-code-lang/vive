-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Characters.Frame

/-! The public character and character-index methods share the
    same decoder and cursor update. Only the indexed variants
    retain the byte offset in their output frame. -/
namespace Vive.Core.Reference.Library.UTF8.Characters

open Collection
open Collection.Stages
variable {idx b : Bool} {s : Cursor}
private theorem publish (hit : s.item b=some a) (h : decoded s.env (Frame.loc b a) a.code d) :
    eval s.env (Plan.args idx) (Plan.out idx b d.1 d.2)=spec idx b s := by
  change Adapter.Call.mk (interpret s.env (Plan.args idx)) s.text.mem s.text.policy 0 true
    (interpret s.env (Frame.fields idx b d.1 d.2)) s.text.mem=_
  rw [Frame.input,Frame.returned s hit h.1 h.2]; simp [spec,hit]
private theorem empty (miss : s.item b=none) :
    eval s.env (Plan.args idx) (refuse (Plan.args idx))=spec idx b s := by
  change Adapter.Call.mk (interpret s.env (Plan.args idx)) s.text.mem s.text.policy 0 false
    (interpret s.env (Plan.args idx)) s.text.mem=_
  rw [Frame.input]; simp [spec,miss,s.fixed miss]
theorem equivalent (idx b : Bool) (s : Cursor) : (Plan.advance idx b).spec s.env=spec idx b s := by
  let result := finish (Plan.decode b) (fun d => Plan.out idx b d.1 d.2)
  have h : (Plan.advance idx b).spec s.env=
      eval s.env (Plan.args idx) (if s.lo<s.hi then result else refuse (Plan.args idx)) := by
    unfold Plan.advance eval Contract.spec Contract.answer
    simp only [Adapter.Diagram.eval,Laws.lt,Frame.front_,Frame.back_,decide_eq_true_eq]
    split <;> rfl
  rw [h]
  cases got : s.item b
  · rw [if_neg (Nat.not_lt.mpr (Nat.le_of_eq (s.idle got).symm))]
    exact empty got
  · rw [if_pos (s.live got)]
    exact (Frame.reached s got).publish (fun _ x => publish got x)
def read? (idx b : Bool) :=
  Reachable.certifyTrips? 3 (Plan.advance idx b) Cursor.env (spec idx b) (equivalent idx b) full

end Vive.Core.Reference.Library.UTF8.Characters
