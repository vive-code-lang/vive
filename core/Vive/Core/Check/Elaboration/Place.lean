-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceOperands
import Vive.Core.Result

namespace Vive.Core.Check.PlaceOperands

/-- After resolving the fields, the only possible prelude borrows a
    resident sequence and substitutes its descriptor as the parent. -/
inductive Opened (b : Builder) (site : Line) : Builder × Line → Prop where
  | direct : Opened b site (b,site)
  | view (op : site.words = "view.open" :: dst :: src :: args)
      (source : b.index src = .ok i) (target : b.index dst = .ok j)
      (storage : ¬b.slots[i]!.ty.isWindow) (compatible : lendsRange b.slots[i]!.ty (windowParent b.slots[j]!.ty)) :
    Opened b site (b.lend site src (windowParent b.slots[j]!.ty) true,
      {site with content := ["view.open",dst,(b.lend site src (windowParent b.slots[j]!.ty) true).slots.back!.name] ++ args})

theorem operation_cases (ok : operation rs d site b = .ok pair) :
    ∃ mid row, resolvePlaces rs d site b = .ok (mid,row) ∧ Opened mid row pair := by
  unfold operation at ok
  obtain ⟨⟨mid,row⟩,placed,ok⟩ := Result.bind_ok ok
  refine ⟨mid,row,placed,?_⟩
  dsimp only at ok
  repeat' first
    | cases Except.ok.inj ok
      first | exact .direct | apply Opened.view <;> assumption
    | obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    | split at ok
    | contradiction

end Vive.Core.Check.PlaceOperands
