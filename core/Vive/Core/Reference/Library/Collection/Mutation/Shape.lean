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
def shape : Object → Option Form
  | .source s => some s.kind.erased
  | .acquired d _ => some (space d)
  | .revised _ s _ _ => shape s
  | _ => none
theorem shaped (r : Input) (x : Object) (h : shape x=some f) : form (x.value r)=some f := by
  cases x <;> try contradiction
  case source s => exact (raw (r.store s)).trans h
  case acquired d n => exact (supply r d _).trans h
  case revised e t pos item => exact (e.preserves _ _ _).trans (shaped r t h)
end Mutation

end Vive.Core.Reference.Library.Collection
