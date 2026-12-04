-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Available
import ViveProofs.Renderer.Words.Snapshots

/-! Each reached capacity comparison reads the retained descriptor
    and current bound. A successful comparison proves that the
    original bound fits within the original descriptor. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views (Capacity)
open C.Views.Counted (operand constant)
open Workers (WordVal)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f : Member p unit.definitions} (cur : Current im notes policy scope m f start pc s cs loc)
variable {v : C.Scalar.Place} {get : C.Scalar.Lookup} {len n : UInt64}

private theorem word (k : UInt64) : WordVal get (constant k) k := eval_literal (word_range k)

private theorem testOne (t : Capacity.Test) (pos : t.stride ≠ 0) (arg : WordVal get (operand v) n)
    (extent : WordVal get (C.Views.Tiling.extent t.view) len) :
    ∃ b, Renderer.Test get (t.expr v) b ∧ (b = true → n.toNat ≤ len.toNat) := by
  have divides {expr size} (ok : WordVal get expr size) :=
    (eval_binary .div ok (word t.stride)).trans (Words.Division.quotient pos)
  have cut {size : UInt64} (ok : n ≤ size / t.stride) : n.toNat ≤ size.toNat := by
    rw [UInt64.le_iff_toNat_le,UInt64.toNat_div] at ok
    exact Nat.le_trans ok (Nat.div_le_self ..)
  unfold Capacity.Test.expr
  cases selected : t.offset with
  | none => exact ⟨_,(asWord arg).le (asWord (divides extent)),fun h => cut (of_decide_eq_true h)⟩
  | some k =>
    have safe := (eval_binary .ge extent (word k)).trans (Words.ge len k)
    have room := (eval_binary .sub extent (word k)).trans (Words.sub len k)
    refine ⟨_,eval_and safe ((asWord arg).le (asWord (divides room))),?_⟩
    intro yes
    obtain ⟨first,cmp⟩ := Bool.and_eq_true_iff.mp yes
    have h := cut (of_decide_eq_true cmp)
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (of_decide_eq_true first))] at h
    omega

private def facts (vars : C.Views.Vars) (j : Nat) (ts : Capacity.Tests) :=
  ts.views.filterMap fun v => (C.Views.view? vars v).map (·,j)

include cur in
private theorem allTests (ts : Capacity.Tests) (pos : ts.safe) (arg : WordVal (C.Views.lookup f.worker.vars cs) (operand v) n)
    (limit : Range.word start j ≤ n.toNat) (available : ∀ v ∈ ts.views, Available f v) :
    ∃ b, Renderer.Test (C.Views.lookup f.worker.vars cs) (ts.expr v) b ∧
      (b = true → Allowed (facts f.worker.vars j ts) start) := by
  induction ts with
  | single t =>
    obtain ⟨k,size,view,expr,eq⟩ := lengthRetained cur (available _ (.head _))
    obtain ⟨b,test_,enough⟩ := testOne t (bne_iff_ne.mp pos) arg expr
    refine ⟨b,test_,fun yes => ?_⟩
    have fit : holds start (k,j) := decide_eq_true (eq.symm ▸ Nat.le_trans limit (enough yes))
    simp [facts,Capacity.Tests.views,view,Allowed,fit]
  | both a b l r =>
    obtain ⟨ls,rs⟩ := Bool.and_eq_true_iff.mp pos
    obtain ⟨_,left,lf⟩ := l ls (fun _ h => available _ (List.mem_append_left _ h))
    obtain ⟨_,right,rf⟩ := r rs (fun _ h => available _ (List.mem_append_right _ h))
    refine ⟨_,eval_and left right,fun yes => ?_⟩
    obtain ⟨go,take⟩ := Bool.and_eq_true_iff.mp yes
    simpa [facts,Allowed,Capacity.Tests.views] using And.intro (lf go) (rf take)

include cur in
theorem capacity (h : CapacityCheck f cap j) (read : readArg s (.reg j) = .ok n)
    (count : C.Views.value (C.Views.lookup f.worker.vars cs) cap.trip.count = some trips) :
    ∃ l, cap.choose (C.Views.lookup f.worker.vars cs) = some l ∧
      (l = cap.trip.yes ∨ l = cap.trip.no) ∧ Allowed (C.Views.offered f.worker.vars l (.capacity cap)) start := by
  have arg := Views.cell h.bound (cur.storage.wideWord h.bound read)
  obtain ⟨flag,raw,ok⟩ := allTests cur h.tests h.safe arg (firstBound cur h.limit read) h.views
  have tests : C.Views.test (C.Views.lookup f.worker.vars cs) cap.guard_ = some flag := by rw [h.test_]; exact condition raw
  by_cases pass : cap.trip.takes trips ∧ flag
  · refine ⟨cap.trip.yes,by simp [Capacity.choose,Capacity.allowed,count,pass.1,tests,pass.2],.inl rfl,?_⟩
    simpa [C.Views.offered,Capacity.claims,h.proposed,h.bound,facts,Id.run] using ok pass.2
  · refine ⟨cap.trip.no,?_,.inr rfl,by simp [C.Views.offered,Ne.symm h.distinct,Allowed]⟩
    by_cases accepts : cap.trip.takes trips
    · have no : flag = false := by cases flag <;> simp_all
      simp [Capacity.choose,Capacity.allowed,count,tests,accepts,no]
    · simp [Capacity.choose,Capacity.allowed,count,accepts]

end ViveProofs.Renderer.Views.Group
