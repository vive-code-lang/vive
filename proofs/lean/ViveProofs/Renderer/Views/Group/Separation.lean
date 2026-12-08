-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import ViveProofs.Renderer.Views.Group.States

/-! Propagate the range pairs demanded by the emitted group. Each
    suspended caller contributes its incoming range facts and the
    exact window selection at the corresponding source call. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open Transfers.Separation (Accounts Separate Apart)
variable {root sym : String} {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions}

private theorem lookup (f : Member p texts) : p.findProc? f.proc.decl.name = some f.proc := by
  have key : f.proc.decl.name = f.key.1 := by simpa using List.find?_some (source f)
  rw [key]
  exact f.found

private theorem current (path : StagedPath p policy f.proc start pc s)
    (origin : Accounts im.separation.claims f.proc start) : Accounts im.separation.claims f.proc s :=
  im.separation.history (by unfold Transfers.Retention.Covers; intros; assumption) origin (lookup f)
    (path.preserves im.separation.kept)

theorem Stack.accounted (stack : Stack im notes policy scope m f start ks ls) : Accounts im.separation.claims f.proc start := by
  induction stack with
  | root _ ranges => exact ranges
  | push b site _ before prep _ form ih =>
    rw [form.proc]
    exact im.separation.forward (List.mem_of_find?_eq_some (source _)) (current (im:=im) before.history ih) site prep (source _)

theorem pairIf (cur : Current im notes policy scope m f start pc s cs loc) (stack : Stack im notes policy scope m f start ks ls)
    (hit : f.worker.fetch loc = some b) (use_ : transfers b) : Separate s 0 1 :=
  current (im:=im) cur.history stack.accounted _ (im.separation.seed _ (transfer_mem cur.member hit use_)) rfl

theorem pairAt (cur : Current im notes policy scope m f start pc s cs loc) (stack : Stack im notes policy scope m f start ks ls)
    (hit : f.worker.fetch loc = some (.copying t)) : Separate s 0 1 :=
  pairIf cur stack hit rfl

theorem disjoint (job : C.Views.Copy.Job) (src : Encodes job.input x) (dst : Encodes job.output y)
    (in_ : job.count ≤ job.input.len) (out : job.count ≤ job.output.len) (safe : Transfers.Separation.Apart x y) : job.disjoint := by
  have lo : job.count.toNat ≤ x.length := src.length ▸ UInt64.le_iff_toNat_le.mp in_
  have hi : job.count.toNat ≤ y.length := dst.length ▸ UInt64.le_iff_toNat_le.mp out
  rcases src.location with rd|⟨rd,_⟩ <;> rcases dst.location with wr|⟨wr,_⟩ <;> simp [C.Views.Copy.Job.disjoint,rd,wr]
  exact (safe.bounds lo hi).imp (src.distinct dst) id

end ViveProofs.Renderer.Views.Group
