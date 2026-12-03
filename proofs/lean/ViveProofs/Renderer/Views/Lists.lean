-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace ViveProofs.Renderer.Views

theorem mapValues {f : α → Option β} {g : α → β} (on : ∀ i ∈ xs, f i = some (g i)) :
    List.mapM f xs = some (List.map g xs) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.mapM_cons,on x (.head _),ih (fun y mem => on y (.tail x mem))]
    rfl

end ViveProofs.Renderer.Views
