-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Arguments
import Vive.Core.Check.CallTyping.Positions
import Vive.Core.Result.Lists

/-! The two call argument checkers establish the same permission rule.
    Whole-view calls use a multiplicity index. Projected calls use the
    separation checker, which also permits provably disjoint windows. -/
namespace Vive.Core.Check.CallTyping

def Permissions (d : Proc) (actuals : List WindowActual) :=
  (∀ a ∈ actuals, a.formal.acceptsCallArg (slotAt d a.slot).ty) ∧
    actuals.Pairwise (fun a b => a.compatible b)

private theorem shared {t a : Ty} (perm : t.acceptsCallArg a) (copy : t.requiresUniqueActual = false) :
    (a.isScalar ∧ t.isScalar) ∨ (a.isView ∧ t.isView ∧ t.isExclusiveView = false) := by
  rcases (Ty.acceptsCallArg_iff _ _).mp perm with rfl | borrowed
  · simp only [Ty.requiresUniqueActual,Ty.isSharedView,Bool.not_eq_false',Bool.or_eq_true,
      Bool.and_eq_true,Bool.not_eq_true'] at copy
    exact copy.imp (fun h => ⟨h,h⟩) (fun h => ⟨h.1,h⟩)
  obtain ⟨left,right⟩ := Ty.lends_windows borrowed
  have nonscalar : t.isScalar = false := by cases t <;> first | rfl | contradiction
  simp [Ty.requiresUniqueActual,Ty.isSharedView,nonscalar] at copy
  exact .inr ⟨Ty.window_view left,copy⟩

private theorem disjoint (a : Ty) (view : a.isView) (scalar : a.isScalar) : False := by
  cases a <;> contradiction

private theorem allowed (ok : checkCallType (.ofProc d) i t = .ok ()) : t.acceptsCallArg (slotAt d i).ty := by
  simp only [checkCallType] at ok
  split at ok <;> first | assumption | contradiction

theorem windowed (ok : checkWindowArgs (.ofProc d) xs = .ok ()) : Permissions d xs := by
  refine ⟨?_,checkWindowArgs_pairs ok⟩
  intro a hit
  simp only [checkWindowArgs,pure_bind] at ok
  split at ok <;> try contradiction
  have yes := Result.forM_ok ok hit
  exact allowed yes

private def whole (a : Nat × Ty) : WindowActual := ⟨a.1,a.2,none⟩

private theorem use_ (ok : checkCallArg (.ofProc d) slots i t = .ok ()) :
    t.acceptsCallArg (slotAt d i).ty ∧ (1 < slots.count i → t.requiresUniqueActual = false) := by
  unfold checkCallArg at ok
  split at ok <;> try contradiction
  rename_i yes
  exact ⟨allowed ok,fun lt => by simpa [lt] using yes⟩

private theorem whole_pairs (all : xs.map Prod.fst = slots) (ok : checkCallArgs (.ofProc d) slots xs = .ok ()) :
    xs.Pairwise (fun a b => (whole a).compatible (whole b) = true) := by
  apply List.pairwise_iff_forall_sublist.mpr
  intro a b pair
  by_cases e : a.1 = b.1
  · have count := (pair.map Prod.fst).count_le b.1
    have twice : 1 < slots.count b.1 := by simp [e,all] at count; omega
    obtain ⟨ap,ac⟩ := use_ (checkCallArgs_member ok a (pair.subset (by simp)))
    obtain ⟨bp,bc⟩ := use_ (checkCallArgs_member ok b (pair.subset (by simp)))
    rw [e] at ap ac
    rcases shared ap (ac twice) with ⟨scalar,x⟩ | ⟨view,x⟩ <;>
      rcases shared bp (bc twice) with ⟨scalar',y⟩ | ⟨view',y⟩
    · simp [whole,WindowActual.compatible,x,y]
    · exact (disjoint _ view' scalar).elim
    · exact (disjoint _ view scalar').elim
    · simp [whole,WindowActual.compatible,x.1,x.2,y.1,y.2]
  · simp [whole,WindowActual.compatible,e]

private theorem const (seq : Sequence i xs fs) (plain : projections xs = []) :
    rows bs xs fs = (callArguments (indices xs) fs bs).map whole := by
  induction seq with
  | nil => rfl
  | @cons _ a s xs fs loc more ih =>

    cases win : a.2 <;> simp [projections,win] at plain
    change WindowActual.mk a.1 (s.ty.subst bs) a.2 :: rows bs xs fs =
      whole (a.1,s.ty.subst bs) :: (callArguments (indices xs) fs bs).map whole
    rw [win,ih (by simpa [projections] using plain)]
    rfl

private theorem slots (seq : Sequence i xs fs) :
    (callArguments (indices xs) fs bs).map Prod.fst = indices xs := by
  induction seq with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

theorem unwindowed (seq : Sequence i xs fs) (plain : projections xs = [])
    (ok : checkCallArgs (.ofProc d) (indices xs) (callArguments (indices xs) fs bs) = .ok ()) :
    Permissions d (rows bs xs fs) := by
  rw [const seq plain]
  refine ⟨?_,List.pairwise_map.mpr (whole_pairs (slots seq) ok)⟩
  intro a hit
  obtain ⟨v,found,rfl⟩ := List.mem_map.mp hit
  exact (use_ (checkCallArgs_member ok v found)).1

end Vive.Core.Check.CallTyping
