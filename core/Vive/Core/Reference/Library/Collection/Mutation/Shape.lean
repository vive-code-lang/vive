-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Value

/-! Owned storage keeps its shape through resizing and resident
    edits. A successful shape projection holds for every input. -/
namespace Vive.Core.Reference.Library.Collection

namespace Mutation
def space : Demand → Form
  | .fresh .owner _ => .owner | .fresh .sparse _ => .sparse | .fresh .buffer _ => .buffer
  | .grow s _ | .shrink s _ => s.kind.erased
private theorem grows (data : Store f) (n : Nat) : form (Demand.grown data n)=some f.erased := by
  unfold Demand.grown; split
  · exact raw data
  · cases f <;> rfl
private theorem shrinks (data : Store f) (n : Nat) : form (Demand.trimmed data n)=some f.erased := by cases f <;> rfl
theorem supply (r : Input) (d : Demand) (id : Nat) : form (d.build r id)=some (space d) := by
  cases d with
  | fresh k _ => cases k <;> rfl
  | grow _ _ => exact grows _ _
  | shrink _ _ => exact shrinks _ _
def Edit.transferred : Edit → Option Form | .openCursor => some .compact | .closeCursor => some .buffer | _ => none
private theorem taken {e : Edit} (tag : form table=some e.space) (out : e.transferred=some k) :
    form (e.perform table i item).item=some k := by
  cases e <;> try contradiction
  all_goals cases table <;> simp [form,Edit.space] at tag
  all_goals exact out
def shape : Object → Option Form
  | .source s => some s.kind.erased
  | .part .. => some .slice
  | .acquired d _ => some (space d)
  | .revised _ s _ _ => shape s
  | .removed e s _ _ => if shape s=some e.space then e.transferred else none
  | _ => none
theorem shaped (r : Input) (x : Object) (h : shape x=some f) : form (x.value r)=some f := by
  cases x <;> try contradiction
  case part => exact h
  case source s => exact (raw (r.store s)).trans h
  case acquired d n => exact (supply r d _).trans h
  case revised e t pos item => exact (e.preserves _ _ _).trans (shaped r t h)
  case removed e t pos item =>
    simp only [shape] at h
    split at h
    · exact taken (shaped r t (by assumption)) h
    · contradiction
end Mutation

end Vive.Core.Reference.Library.Collection
