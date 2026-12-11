-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.WindowSeparation

/-! The ordered sweep decides pairwise operand compatibility in source order. -/
namespace Vive.Core.WindowSeparation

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

private theorem startsLE_trans (a b c : WindowActual) (ab : startsLE a b) (bc : startsLE b c) :
    startsLE a c := by
  rw [startsLE_order] at ab bc ⊢
  exact Std.TransOrd.isLE_trans ab bc

private theorem startsLE_total (a b : WindowActual) : startsLE a b || startsLE b a := by
  simp only [startsLE_order]
  rw [Std.OrientedOrd.eq_swap (a := startOrder b)]
  cases compare (startOrder a) (startOrder b) <;> rfl

private theorem startsLE_compare :
    startsLE = (fun a b => compare (startOrder a) (startOrder b) != .gt) := by
  funext a b
  rw [startsLE_order,isLE_ne_gt]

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
      exact startsLE_trans a b c ab (List.rel_of_pairwise_cons next inTail)

/-- The fast path preserves the exact sweep order, including equal starts. -/
theorem conflict_sorted (xs : List WindowActual) :
    conflict xs = sweepConflict {} (xs.mergeSort fun a b => compare (startOrder a) (startOrder b) != .gt) := by
  rw [← startsLE_compare]
  unfold conflict
  split
  · rw [List.mergeSort_of_sorted (ordered_pairwise (by assumption))]
  · rfl

private theorem windowsApart_comm (a b : Option CallWindow) : windowsApart a b = windowsApart b a := by
  cases a <;> cases b <;> simp only [windowsApart,or_comm,Bool.or_right_comm]

private theorem compatible_symmetric {a b : WindowActual} (h : a.compatible b = true) :
    b.compatible a = true := by
  simpa only [WindowActual.compatible,windowsApart_comm,bne_comm,Bool.and_comm] using h

private theorem Ends.of_before_eq (a b : CallWindow) :
    (ofWindow (some a)).before (some b) = windowBefore a.start a.count b.start := by
  simp only [ofWindow,before,windowBefore]
  cases a.start <;> cases a.count <;> cases b.start <;> simp
  case lit.lit.lit => rintro rfl rfl; simp
  case lit.reg.reg =>
    split <;> apply Bool.eq_iff_iff.mpr <;> simp_all

private theorem Ends.join_before_iff {x y : Ends} :
    (x.join y).before window ↔ x.before window ∧ y.before window := by
  cases window with
  | none => simp [before]
  | some w =>
    cases h : w.start with
    | lit k =>
      cases l : x.literal <;> cases r : y.literal <;> simp [join,before,h,l,r,Nat.max_le]
    | reg k =>
      by_cases same : x.symbol = y.symbol <;> simp [join,before,h,same]
      exact fun a b => same (a.trans b.symm)

/-- For nonempty windows sorted by start, only the forward endpoint can separate them. -/
private theorem Ends.apart_iff {a b : WindowActual} (order : startsLE a b)
    (nonempty : ¬emptyWindow a.window) (next : ¬emptyWindow b.window) :
    (ofWindow a.window).before b.window ↔ windowsApart a.window b.window := by
  cases wa : a.window <;> cases wb : b.window <;> simp [emptyWindow,wa,wb] at nonempty next
  case none.none => rfl
  case none.some v => simp [startsLE,wa,wb] at order
  case some.none u => simp [before,windowsApart,nonempty]
  case some.some u v =>
    have backward : ¬windowBefore v.start v.count u.start := by
      intro reverse
      cases vi : v.start
      case reg => simp [vi,windowBefore] at reverse
      cases ui : u.start
      case reg => simp [startsLE,wa,wb,ui,vi] at order
      cases count : v.count <;> simp [windowBefore,ui,vi,count,← UInt64.toNat_inj] at reverse next
      simp [startsLE,wa,wb,ui,vi,UInt64.le_iff_toNat_le] at order
      omega
    simp [of_before_eq,windowsApart,nonempty,next,backward]

private theorem fits_add {x : WindowEnds} {a b : WindowActual} (order : startsLE a b) :
    fits (addEnd x a.window) b.window ↔ fits x b.window ∧ windowsApart a.window b.window := by
  have empty_left {l r : Option CallWindow} (h : emptyWindow l) : windowsApart l r = true := by
    cases l <;> cases r <;> simp_all [emptyWindow,windowsApart]
  by_cases e : emptyWindow a.window
  · simp [addEnd,e,empty_left e]
  by_cases f : emptyWindow b.window
  · simp [fits,f,(windowsApart_comm a.window b.window).trans (empty_left f)]
  cases x <;> simp [fits,addEnd,e,f,Ends.join_before_iff,Ends.apart_iff order e f]

private theorem byte_not_scalar {t : Ty} (h : t.isByteView) : t.isScalar = false := by
  unfold Ty.isByteView at h
  split at h <;> first | rfl | contradiction

private theorem WindowGroup.views_add_iff {all exclusive : WindowEnds} {a b : WindowActual}
    (same : a.slot = b.slot) (order : startsLE a b) (view : a.formal.isByteView) :
    ((views all exclusive).add a).accept b ↔ (views all exclusive).accept b ∧ a.compatible b := by
  by_cases second : b.formal.isByteView
  · simp only [add,accept,WindowActual.compatible,same,view,second,byte_not_scalar view,
      bne_self_eq_false,Bool.false_and,Bool.false_or,Bool.true_and]
    cases a.formal.byteCarrier == .bytes <;> cases b.formal.byteCarrier == .bytes <;>
      simp [fits_add order]
  · simp [add,accept,second]

/-- Adding an accepted operand introduces exactly one more compatibility condition
    for each later operand of the same slot. -/
private theorem WindowGroup.accept_add_iff {g : WindowGroup} {a b : WindowActual}
    (same : a.slot = b.slot) (order : startsLE a b) (old : g.accept a) :
    (g.add a).accept b ↔ g.accept b ∧ a.compatible b := by
  cases g with
  | empty =>
    by_cases view : a.formal.isByteView
    · have first : empty.add a = (views none none).add a := by simp [add,view,byte_not_scalar view]
      rw [first,views_add_iff same order view]
      simp [accept,fits,WindowActual.compatible,same,view,byte_not_scalar view]
    · cases scalar : a.formal.isScalar <;> simp [add,accept,WindowActual.compatible,same,scalar,view]
  | scalars =>
    constructor
    · intro scalar
      exact ⟨scalar,by simp [WindowActual.compatible,show a.formal.isScalar from old,show b.formal.isScalar from scalar]⟩
    · exact fun h => h.1
  | unique => cases old
  | views all exclusive => exact views_add_iff same order (Bool.and_eq_true_iff.mp old).1

private theorem sweepConflict_iff {p : WindowIndex} {xs : List WindowActual}
    (order : xs.Pairwise (fun a b => startsLE a b = true)) :
    sweepConflict p xs = none ↔ xs.Pairwise (fun a b => a.compatible b = true) ∧
      ∀ b ∈ xs, (p.getD b.slot .empty).accept b = true := by
  induction xs generalizing p with
  | nil => simp [sweepConflict]
  | cons a rest ih =>
    rw [sweepConflict, List.pairwise_cons, List.forall_mem_cons]
    by_cases accepted : (p.getD a.slot .empty).accept a
    · have step {b} (member : b ∈ rest) :
          ((p.insert a.slot ((p.getD a.slot .empty).add a)).getD b.slot .empty).accept b ↔
          (p.getD b.slot .empty).accept b ∧ a.compatible b := by
        by_cases same : a.slot = b.slot
        · simp only [same,Std.HashMap.getD_insert_self] at accepted ⊢
          exact WindowGroup.accept_add_iff same (List.rel_of_pairwise_cons order member) accepted
        · simp [Std.HashMap.getD_insert, WindowActual.compatible, same,Ne.symm same]
      simp only [accepted,if_true,ih order.of_cons, true_and]
      constructor
      · rintro ⟨pairs,checked⟩
        have before {b} (m : b ∈ rest) := (step m).mp (checked b m)
        exact ⟨⟨fun b m => (before m).2,pairs⟩,fun b m => (before m).1⟩
      · rintro ⟨⟨compatible,pairs⟩,prior⟩
        exact ⟨pairs,fun b m => (step m).mpr ⟨prior b m,compatible b m⟩⟩
    · simp [accepted]

/-- Sorting, grouping by slot and merging endpoints preserve the full pairwise test. -/
theorem conflict_none_iff (xs : List WindowActual) :
    conflict xs = none ↔ xs.Pairwise (fun a b => a.compatible b = true) := by
  rw [conflict_sorted,← startsLE_compare,sweepConflict_iff (List.sorted_mergeSort startsLE_trans startsLE_total xs)]
  have perm := List.mergeSort_perm xs startsLE
  constructor
  · exact fun h => perm.pairwise h.1 (fun p => compatible_symmetric p)
  · exact fun h => ⟨perm.symm.pairwise h (fun p => compatible_symmetric p),by simp [WindowGroup.accept]⟩

theorem separated {xs : List WindowActual} (ok : conflict xs = none) :
    xs.Pairwise (fun a b => a.compatible b = true) :=
  (conflict_none_iff xs).mp ok

end Vive.Core.WindowSeparation
