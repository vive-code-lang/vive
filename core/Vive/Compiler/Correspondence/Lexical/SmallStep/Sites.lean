-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Observe

/-! Changing an activation's environment leaves its lexical control
    fixed. A prefix transports when its responses and pending
    observations are also available in the new environment. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
inductive Shadows (i j : ι) : {α : Type} → Code ι α → Code ι α → Prop where
  | done : Shadows i j (.done v) (.done v)
  | blocked : Shadows i j .blocked .blocked
  | request (next : ∀ v, Shadows i j (k v) (b v)) : Shadows i j (.request i n args k) (.request j n args b)
  | seq (head : Shadows i j x y) (next : ∀ v, Shadows i j (k v) (b v)) : Shadows i j (.seq x k) (.seq y b)
  | loop (body : ∀ v, Shadows i j (a v) (b v)) : Shadows i j (.loop a x) (.loop b x)

namespace Shadows
variable {ι : Type} {i j : ι} {left right : Responses ι ω}

theorem compute (c : Computation α) : Shadows i j (Code.compute i c) (Code.compute j c) := by
  induction c with
  | done => exact .done
  | early => exact .blocked
  | ask _ _ _ ih => exact .request ih

variable (reply : ∀ e a b, left i e a b → right j e a b)
include reply

theorem run (h : Run left x s v t) (sim : Shadows i j x y) : Run right y s v t := by
  induction h with
  | done => cases sim; exact .done
  | send ans _ ih =>
    cases sim with | request k => exact .send (reply _ _ _ ans) (ih (k _))
  | seq _ _ ih it =>
    cases sim with | seq first k => exact .seq (ih first) (it (k _))
  | stop _ ih =>
    cases sim with | loop f => exact .stop (ih (f _))
  | more _ _ ih it =>
    cases sim with | loop f => exact .more (ih (f _)) (it (.loop f))

theorem listens (marks : ∀ req args m, watch i req args m → other j req args m)
    (h : Notices left watch x m) (sim : Shadows i j x y) : Notices right other y m := by
  induction h with
  | here mark => cases sim; exact .here (marks _ _ _ mark)
  | reply ans _ ih =>
    cases sim with | request k => exact .reply (reply _ _ _ ans) (ih (k _))
  | first _ ih =>
    cases sim with | seq first _ => exact .first (ih first)
  | next ran _ ih =>
    cases sim with | seq first k => exact .next (run reply ran first) (ih (k _))
  | body _ ih =>
    cases sim with | loop f => exact .body (ih (f _))
  | again ran _ ih =>
    cases sim with | loop f => exact .again (run reply ran (f _)) (ih (.loop f))

end Shadows

end SmallStep

end Vive.Compiler.Correspondence.Lexical
