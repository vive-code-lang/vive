-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Available
import ViveProofs.Renderer.Views.Group.Occupancy
import ViveProofs.Renderer.Views.Preheader.Capacity

/-! Each reached capacity comparison reads the retained descriptor
    and current bound. A successful comparison proves that the
    original bound fits within the original descriptor. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views (Capacity)
open C.Views.Counted (operand constant)
open Workers (WordVal)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f : Member p unit.definitions} {projection : Option (ViewC.Projection.Body cfg f)} (cur : Current im notes policy scope m f start pc s cs loc projection)
variable {v : C.Scalar.Place} {get : C.Scalar.Lookup} {len n : UInt64}

private theorem testOne (t : Capacity.Test) (pos : t.stride ≠ 0) (arg : WordVal get (operand v) n)
    (extent : WordVal get (C.Views.Tiling.extent t.view) len) :
    ∃ b, Renderer.Test get (t.expr v) b ∧ (b = true → n.toNat ≤ len.toNat) := by
  obtain ⟨b,run_,bound⟩ := Renderer.Views.Preheader.capacity t pos arg extent
  refine ⟨b,run_,fun yes => ?_⟩
  have enough := bound yes
  have nonzero : 1 ≤ t.stride.toNat := Nat.pos_of_ne_zero fun h => pos (UInt64.toNat_inj.mp h)
  have size := Nat.mul_le_mul_left n.toNat nonzero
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
  have raw : readArg (representedBy projection s) (.reg j) = .ok n := by
    simpa only [readArg,liveAt,visible h.bound] using read
  have arg := Views.cell h.bound (cur.storage.wideWord h.bound raw)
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
