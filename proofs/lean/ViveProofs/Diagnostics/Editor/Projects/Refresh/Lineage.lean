-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Refresh.Origins

/-! The chronological path of an error from its originating check through exact intervening cache and IO states. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Refresh
open Vive.Editor
open Returned

def identity (spec : PackageInput) := spec.request.identity

theorem Sequence.concat (left : Sequence texts c xs initial_ u cache v) (right : Sequence texts c ys cache v last w) :
    Sequence texts c (xs ++ ys) initial_ u last w := by
  induction left with
  | done => exact right
  | next one _ ih => exact .next one (ih right)

theorem Sequence.snoc (before_ : Sequence texts c xs initial_ u cache v) (one : Change texts c spec cache v last w) :
    Sequence texts c (xs ++ [spec]) initial_ u last w := before_.concat (.next one .done)

theorem Complaint.change (issue : Complaint owner texts msg) (table : before_.2 = issue.table) (due : ¬skip c owner before_) :
    Change texts c owner before_ issue.start (update owner before_ (.error msg)) issue.stop := by
  apply Change.inspected due
  rw [table]
  exact .rejected (gather_ok.mpr issue.inputs) issue.issued issue.located

theorem Blocker.change (due : ¬skip c spec cache) (b : Blocker cache.2 spec i dep msg) :
    Change texts c spec cache v (update spec cache (.error msg)) v :=
  .inspected due (.blocked (gather_error.mpr ⟨_,_,b⟩))

/-- A chronological path through the manifest. At issuance the prefix
    reaches the actual check's input world and image table. Each later
    step either leaves the current consumer's key alone, or transmits
    exactly its message as the first unusable provider of a new consumer. -/
inductive Lineage {owner texts msg} (issue : Complaint owner texts msg) (c : Option String) (init : Cache) (u : IO.RealWorld) :
    List PackageInput → Cache → IO.RealWorld → String → Prop
  | issued (prior : Sequence texts c xs init u cache issue.start) (table : cache.2 = issue.table) (due : ¬skip c owner cache) :
      Lineage issue c init u (xs ++ [owner]) (update owner cache (.error msg)) issue.stop (identity owner)
  | propagated (prev : Lineage issue c init u xs cache v key) (due : ¬skip c spec cache)
      (first : Blocker cache.2 spec i key msg) :
      Lineage issue c init u (xs ++ [spec]) (update spec cache (.error msg)) v (identity spec)
  | passed (prev : Lineage issue c init u xs cache v key) (other : identity spec ≠ key) (step : Change texts c spec cache v next_ w) :
      Lineage issue c init u (xs ++ [spec]) next_ w key

theorem Lineage.sequence {issue : Complaint owner texts msg} (p : Lineage issue c init u xs cache v k) :
    Sequence texts c xs init u cache v := by
  induction p with
  | issued pre table due => exact pre.snoc (issue.change table due)
  | propagated _ due first ih => exact ih.snoc (Blocker.change due first)
  | passed _ _ step ih => exact ih.snoc step

theorem Lineage.read {issue : Complaint owner texts msg} (p : Lineage issue c init u xs cache v k) :
    cache.2[k]? = some (.error msg) := by
  induction p with
  | issued => exact Std.HashMap.getElem?_insert_self
  | propagated => exact Std.HashMap.getElem?_insert_self
  | passed _ other step ih =>
    unfold identity at other
    cases step with
    | retained => exact ih
    | inspected => simpa [update,Std.HashMap.getElem?_insert,other] using ih

theorem Lineage.explains {issue : Complaint owner texts msg} (p : Lineage issue c init u xs cache v k)
    (included : ∀ s ∈ xs, s ∈ pkgs) : Explains pkgs (some texts) k msg := by
  induction p with
  | issued => exact .failed (included _ (by simp)) issue
  | propagated prev _ first ih =>
    exact .propagated ⟨_,_,_,included _ (by simp),rfl,first,prev.read⟩ (ih (fun s hs => included s (List.mem_append_left _ hs)))
  | passed _ _ _ ih => exact ih (fun s hs => included s (List.mem_append_left _ hs))

/-- The exact prefix and suffix on either side of the originating
    check, with the suffix starting at the located error's world. -/
theorem Lineage.split {issue : Complaint owner texts msg} (p : Lineage issue c init u xs cache v k) :
    ∃ before_ after_ buf, xs = before_ ++ owner :: after_ ∧
      Sequence texts c before_ init u buf issue.start ∧ buf.2 = issue.table ∧ ¬skip c owner buf ∧
      Sequence texts c after_ (update owner buf (.error msg)) issue.stop cache v := by
  induction p with
  | issued prior table due => exact ⟨_,[],_,rfl,prior,table,due,.done⟩
  | propagated _ due first ih =>
    obtain ⟨_,_,_,rfl,pre,tab,check,post⟩ := ih
    exact ⟨_,_,_,List.append_assoc ..,pre,tab,check,post.snoc (Blocker.change due first)⟩
  | passed _ _ step ih =>
    obtain ⟨_,_,_,rfl,pre,tab,check,post⟩ := ih
    exact ⟨_,_,_,List.append_assoc ..,pre,tab,check,post.snoc step⟩

end Projects.Refresh

end ViveProofs.Diagnostics.Editor
