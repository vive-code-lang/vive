-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Postorder.Closure

namespace Vive.Analysis.Postorder
variable {α : Type} {next other : α → Except String (List α)}

theorem Visit.transfer (run : Visit next path todo done c out d)
    (same : ∀ x ∈ out, ∀ ys, next x = .ok ys → other x = .ok ys) :
    Visit other path todo done c out d := by
  induction run with
  | finish => exact .finish
  | reuse known _ ih => exact .reuse known (ih same)
  | cycle fresh seen _ ih => exact .cycle fresh seen (ih same)
  | expand new_ ready found _ tail child later =>
    exact .expand new_ ready (same _ (tail.keeps (by simp)) _ found)
      (child (fun x hx => same x (tail.keeps (List.mem_append_left _ hx)))) (later same)

theorem transfer [BEq α] [Hashable α] [LawfulBEq α] (ran : ofRoots roots next = .ok (out,d))
    (same : ∀ x ∈ out, ∀ ys, next x = .ok ys → other x = .ok ys) :
    ofRoots roots other = .ok (out,d) := ofRoots_iff.mpr ((ofRoots_visit ran).transfer same)

end Vive.Analysis.Postorder
