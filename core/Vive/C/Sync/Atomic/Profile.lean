-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Atomic.Frame
import Vive.Core.Reference.Library.Dialogue.Layouts

/-! The parsed operations and their declared word ABI. Each output slot is staged on the returned edge. Retained inputs come from the caller, and a refused creation reports a vacant handle. -/
namespace Vive.C.Sync.Atomic

open Core.Reference.Library
open Dialogue (Layout Matches)

def Op.profile : Op → Dialogue.Replies
  | .create => ⟨#[.keep 0,.word],#[.keep 0,.vacant]⟩
  | .clone | .release => .uniform #[.keep 0]
  | .load => .uniform #[.keep 0,.word]
  | .store => .uniform #[.keep 0,.keep 1]
  | .modify _ => .uniform #[.keep 0,.keep 1,.word]
  | .compare => .uniform #[.keep 0,.keep 1,.keep 2,.word]

theorem matched {q : Request} (lib : Checked text) (ran : run text heap q = some out) :
    Matches q.op.profile q.args out.reply.ok (q.raw out.reply.output) := by
  obtain ⟨shape,_⟩ := Public.initializes lib ran
  rcases out with ⟨_,⟨ok,value⟩,_⟩
  cases q <;> cases value <;> cases ok <;> try contradiction
  all_goals
    refine ⟨rfl,?_⟩
    first
    | exact Layout.one rfl
    | exact Layout.two rfl rfl
    | exact Layout.two rfl ⟨_,rfl⟩
    | exact Layout.three rfl rfl ⟨_,rfl⟩
    | exact Layout.four rfl rfl rfl ⟨_,rfl⟩

theorem decoded (ok : operands op xs key = some q) : q.op = op ∧ q.args = xs := by
  unfold operands at ok
  split at ok <;> try contradiction
  all_goals cases ok; exact ⟨rfl,Array.toList_inj.mp (by symm; assumption)⟩

end Vive.C.Sync.Atomic
