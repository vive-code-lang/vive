-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.WindowSeparation

/-! A successful sweep establishes pairwise compatibility in source order. -/
namespace Vive.Core.WindowSeparation

private theorem Ends.join_before {x y : Ends} (ok : (x.join y).before window = true) :
    x.before window = true ∧ y.before window = true := by
  cases window with
  | none => cases ok
  | some w =>
    cases h : w.start with
    | lit k =>
      cases l : x.literal <;> cases r : y.literal <;> simp_all [join,before,h,Nat.max_le]
    | reg k =>
      by_cases same : x.symbol = y.symbol <;> simp_all [join,before,h]

private theorem Ends.sound {a b : Option CallWindow} (ok : (ofWindow a).before b = true) :
    windowsApart a b = true := by
  cases a with
  | none => cases b with
    | none => cases ok
    | some b => cases k : b.start <;> simp [ofWindow,before,k] at ok
  | some a =>
    cases b with
    | none => cases ok
    | some b =>
      have forward : windowBefore a.start a.count b.start := by
        cases i : a.start <;> cases n : a.count <;> cases j : b.start <;>
          simp_all [ofWindow,before,windowBefore] <;> split at ok <;> simp_all
      simp [windowsApart,forward]

private theorem windowsApart_comm (a b : Option CallWindow) : windowsApart a b = windowsApart b a := by
  cases a <;> cases b <;> simp only [windowsApart,or_comm,Bool.or_right_comm]

private theorem add_fits {x : WindowEnds} {a b : Option CallWindow}
    (accepted : fits (addEnd x a) b = true) :
    fits x b = true ∧ windowsApart a b = true := by
  have empty_left {l r : Option CallWindow} (h : emptyWindow l) : windowsApart l r = true := by
    cases l <;> cases r <;> simp_all [emptyWindow, windowsApart]
  by_cases e : emptyWindow b
  · exact ⟨by simp [fits,e], (windowsApart_comm a b).trans (empty_left e)⟩
  by_cases f : emptyWindow a
  · exact ⟨by simpa [addEnd,f] using accepted,empty_left f⟩
  cases x with
  | none =>
    exact ⟨by simp [fits], Ends.sound (by simpa [fits,addEnd,e,f] using accepted)⟩
  | some x =>
    obtain ⟨left,right⟩ := Ends.join_before (show (x.join (Ends.ofWindow a)).before b = true by
      simpa [fits,addEnd,e,f] using accepted)
    exact ⟨by simp [fits,left], Ends.sound right⟩

private theorem WindowGroup.views_step {all exclusive : WindowEnds} {a b : WindowActual}
    (view : a.formal.isByteView)
    (ok : ((views all exclusive).add a).accept b = true) :
    (views all exclusive).accept b = true ∧ a.compatible b = true := by
  by_cases ra : a.formal.byteCarrier = .bytes <;> by_cases rb : b.formal.byteCarrier = .bytes <;>
    simp only [add,accept,beq_iff_eq,ra,rb,ite_true,ite_false,Bool.and_eq_true] at ok ⊢
  · exact ⟨ok, by simp [WindowActual.compatible,view,ok.1,ra,rb]⟩
  all_goals
    obtain ⟨earlier,apart⟩ := add_fits ok.2
    exact ⟨⟨ok.1,earlier⟩, by simp [WindowActual.compatible,view,ok.1,apart]⟩

private theorem WindowGroup.accept_add {g : WindowGroup} {a b : WindowActual}
    (old : g.accept a = true) (ok : (g.add a).accept b = true) :
    g.accept b = true ∧ a.compatible b = true := by
  cases g with
  | empty =>
    by_cases scalar : a.formal.isScalar
    · simp [add,accept,scalar] at ok
      simp [accept,WindowActual.compatible,scalar,ok]
    by_cases view : a.formal.isByteView
    · have first : empty.add a = (views none none).add a := by simp [add,scalar,view]
      rw [first] at ok
      exact ⟨rfl, (views_step view ok).2⟩
    · simp [add,accept,scalar,view] at ok
  | scalars => simp_all [accept,add,WindowActual.compatible]
  | unique => cases old
  | views all exclusive => exact views_step (Bool.and_eq_true_iff.mp old).1 ok

private theorem sweepConflict_sound {p : WindowIndex} {xs : List WindowActual}
    (ok : sweepConflict p xs = none) :
    xs.Pairwise (fun a b => a.compatible b = true) ∧
    ∀ b ∈ xs, (p.getD b.slot .empty).accept b = true := by
  induction xs generalizing p with
  | nil => simp
  | cons a rest ih =>
    simp only [sweepConflict] at ok
    split at ok
    case isFalse => cases ok
    rename_i accepted
    obtain ⟨pairs,previous⟩ := ih ok
    have step {b} (member : b ∈ rest) :
        (p.getD b.slot .empty).accept b = true ∧ a.compatible b = true := by
      have earlier := previous b member
      by_cases same : a.slot = b.slot
      · simp only [same,Std.HashMap.getD_insert_self] at accepted earlier
        exact WindowGroup.accept_add accepted earlier
      · exact ⟨by simpa [Std.HashMap.getD_insert,same,Ne.symm same] using earlier,
          by simp [WindowActual.compatible,same]⟩
    exact ⟨List.pairwise_cons.mpr ⟨fun b m => (step m).2,pairs⟩,fun b m =>
      (List.mem_cons.mp m).elim (fun eq => eq ▸ accepted) (fun mem => (step mem).1)⟩

private theorem compatible_symmetric {a b : WindowActual} (h : a.compatible b = true) :
    b.compatible a = true := by
  simpa only [WindowActual.compatible,windowsApart_comm,bne_comm,Bool.and_comm] using h

def startOrder (a : WindowActual) : Nat × Nat := match a.window with
  | some w => match w.start with | .lit i => (0,i.toNat) | .reg i => (1,i)
  | none => (2,0)

private theorem isLE_ne_gt (o : Ordering) : o.isLE = (o != .gt) := by cases o <;> rfl

private theorem startsLE_order (a b : WindowActual) :
    startsLE a b = (compare (startOrder a) (startOrder b)).isLE := by
  have le (i j : Nat) : decide (i ≤ j) = (compare i j).isLE := by
    apply Bool.eq_iff_iff.mpr
    simp only [isLE_ne_gt,bne_iff_ne,Nat.compare_ne_gt,decide_eq_true_eq]
  cases aw : a.window <;> cases bw : b.window <;> simp only [startsLE,startOrder,aw,bw]
  case none.none => rfl
  case none.some y => cases y.start <;> rfl
  case some.none x => cases x.start <;> rfl
  case some.some x y =>
    cases x.start <;> cases y.start <;> first | rfl | exact le _ _

private theorem ordered_pairwise {xs : List WindowActual} (ok : ordered xs = true) :
    xs.Pairwise (fun a b => startsLE a b = true) := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rw [ordered] at ok
      obtain ⟨ab,ok⟩ := Bool.and_eq_true_iff.mp ok
      have next := ih ok
      refine List.pairwise_cons.mpr ⟨?_,next⟩
      intro c member
      rcases List.mem_cons.mp member with rfl | inTail
      · exact ab
      have bc := List.rel_of_pairwise_cons next inTail
      rw [startsLE_order] at ab bc ⊢
      exact Std.TransOrd.isLE_trans ab bc

/-- The fast path preserves the exact sweep order, including equal starts. -/
theorem conflict_sorted (xs : List WindowActual) :
    conflict xs = sweepConflict {} (xs.mergeSort fun a b => compare (startOrder a) (startOrder b) != .gt) := by
  have same : startsLE = (fun a b => compare (startOrder a) (startOrder b) != .gt) := by
    funext a b
    rw [startsLE_order,isLE_ne_gt]
  rw [← same]
  unfold conflict
  split
  · rw [List.mergeSort_of_sorted (ordered_pairwise (by assumption))]
  · rfl

theorem separated {xs : List WindowActual} (ok : conflict xs = none) :
    xs.Pairwise (fun a b => a.compatible b = true) := by
  rw [conflict_sorted] at ok
  exact (List.mergeSort_perm xs _).pairwise (sweepConflict_sound ok).1 (fun h => compatible_symmetric h)

end Vive.Core.WindowSeparation
