-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.LinkedKeys.Shape

/-! Both search outcomes release the temporary views of the rows
    and links. The caller keeps the original list and query views. -/
namespace ViveProofs.Libraries.Authored.Membership
open Vive.Core Reference Reference.Library Collection.Linked IndexedSort
variable (z : Worker rs p q ty)

include z in
theorem hit (yes : P) (s : Bank) :
    At p pol q 11 21 m (state a x cur s) (Slices.decision (args a x) m P) := by
  refine At.endLoans (z.body.site 21) rfl ?_
  refine At.write (z.body.site 9) 2 1 rfl ?_
  exact At.finish (z.body.site 10) (args a x (word 1)) rfl ⟨true,rfl,rfl,rfl,by simp [yes]⟩

include z in
theorem miss (no : ¬P) (s : Bank) :
    At p pol q 11 18 m (state a x cur s) (Slices.decision (args a x) m P) := by
  refine At.endLoans (z.body.site 18) rfl ?_
  refine At.write (z.body.site 15) 2 0 rfl ?_
  exact At.finish (z.body.site 16) (args a x (word 0)) rfl ⟨false,rfl,rfl,rfl,by simp [no]⟩

include z in
theorem begin {a : Arena} (body : ∀ s, At p pol q 11 3 m (state a x a.front s) P) :
    Produces p pol (Machine.frame q (args a x none)) m P := by
  let entry := (Bank.empty.set 0 (IndexedSort.ref a.pack)).set 1 (IndexedSort.ref x)
  refine Produces.start z.body (s:=entry) (n:=11) ?_ rfl
  refine At.write (z.body.site 0) 3 a.front rfl ?_
  refine At.borrow (z.body.site 1) (source a) rfl ?_
  refine At.borrow (z.body.site 2) (link a) rfl ?_
  exact At.rebase body rfl

end ViveProofs.Libraries.Authored.Membership
