-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result

namespace Vive.Core.Result

theorem mapM_produced {xs : List α} {f : α → Result β} {ys : List β}
    (done : xs.mapM f = .ok ys) (hit : y ∈ ys) : ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases Except.ok.inj done; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at done
    obtain ⟨v,h,done⟩ := bind_ok done
    obtain ⟨vs,t,done⟩ := bind_ok done
    cases Except.ok.inj done
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨x,List.mem_cons_self,h⟩
    obtain ⟨a,ha,k⟩ := ih t hit
    exact ⟨a,List.mem_cons_of_mem _ ha,k⟩

end Vive.Core.Result
