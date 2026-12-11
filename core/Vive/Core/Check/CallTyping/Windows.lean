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
  unfold startsLE startOrder
  cases a.window <;> cases b.window <;> dsimp only
  case none.none => rfl
  case none.some y => cases y.start <;> rfl
  case some.none x => cases x.start <;> rfl
  case some.some x y =>
    cases x.start <;> cases y.start <;> first | rfl | exact le _ _

theorem startsLE_trans (a b c : WindowActual) (ab : startsLE a b) (bc : startsLE b c) :
    startsLE a c := by
  rw [startsLE_order] at ab bc ⊢
  exact Std.TransOrd.isLE_trans ab bc

theorem startsLE_total (a b : WindowActual) : startsLE a b || startsLE b a := by
  simp only [startsLE_order]
  rw [Std.OrientedOrd.eq_swap (a := startOrder b)]
  cases compare (startOrder a) (startOrder b) <;> rfl

private theorem startsLE_compare :
    startsLE = (fun a b => compare (startOrder a) (startOrder b) != .gt) := by
  funext a b
  rw [startsLE_order,isLE_ne_gt]

theorem ordered_pairwise {xs : List WindowActual} (ok : ordered xs = true) :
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

theorem compatible_symmetric {a b : WindowActual} (h : a.compatible b = true) :
    b.compatible a = true := by
  simpa only [WindowActual.compatible,windowsApart_comm,bne_comm,Bool.and_comm] using h

private theorem Boundary.empty_precedes (b : Boundary) (backward) : empty.precedes b backward := by cases b <;> rfl

private theorem Boundary.precedes_empty (b : Boundary) (backward) : b.precedes empty backward := by cases b <;> rfl

private theorem Boundary.fits_eq (b : Boundary) (w : Option CallWindow) (backward) :
    b.fits w backward = b.precedes (ofWindow w (!backward)) backward := by
  cases b <;> first | rfl | exact (empty_precedes _ _).symm

private theorem Boundary.join_precedes (x y z : Boundary) (backward) :
    (x.join y backward).precedes z backward ↔ x.precedes z backward ∧ y.precedes z backward := by
  cases x
  case empty => simp [join,empty_precedes]
  all_goals cases y
  case unknown.empty | literal.empty | symbol.empty => simp [join,empty_precedes]
  case symbol.symbol i j =>
    by_cases h : i = j
    · simp [join,h]
    cases z <;> simp [join,precedes,h]
    exact fun a b => h (a.trans b.symm)
  all_goals cases z
  case literal.literal.literal i j k =>
    cases backward <;> simp [join,precedes,Nat.max_le,Nat.le_min]
  all_goals simp only [join,precedes,Bool.false_eq_true,false_and,and_false,and_self]

private theorem Boundary.precedes_swap (x y : Boundary) :
    x.precedes y true = y.precedes x false := by
  cases x <;> cases y <;> try rfl
  apply Bool.eq_iff_iff.mpr
  simp only [precedes,beq_iff_eq]
  exact eq_comm

private theorem Boundary.join_fits (x y : Boundary) (w : Option CallWindow) (backward) :
    (x.join y backward).fits w backward ↔ x.fits w backward ∧ y.fits w backward := by
  simp only [fits_eq,join_precedes]

private theorem Boundary.stop_unknown (i n : Arg) : (stop i n).precedes unknown false = false := by
  cases i <;> cases n <;> try rfl
  case lit.reg i k => by_cases h : i = 0 <;> simp [stop,precedes,h]

private theorem Boundary.stop_start (i n j : Arg) :
    (stop i n).precedes (start j) false = windowBefore i n j := by
  apply Bool.eq_iff_iff.mpr
  cases i <;> cases n
  case lit.reg i k => by_cases h : i = 0 <;> cases j <;> simp [stop,start,precedes,windowBefore,h]
  all_goals cases j <;> simp [stop,start,precedes,windowBefore]
  case lit.lit.lit => rintro rfl rfl; simp

/-- For nonempty windows sorted by start, only the forward endpoint can separate them. -/
private theorem Boundary.apart_iff {a b : WindowActual} (order : startsLE a b) :
    (ofWindow a.window false).precedes (ofWindow b.window true) false ↔ windowsApart a.window b.window := by
  cases wa : a.window <;> cases wb : b.window
  case none.none => rfl
  case none.some v => simp [startsLE,wa,wb] at order
  case some.none u =>
    by_cases e : u.count = .lit 0 <;> simp [ofWindow,windowsApart,e,empty_precedes,stop_unknown]
  case some.some u v =>
    by_cases emptyU : u.count = .lit 0
    · simp [ofWindow,windowsApart,emptyU,empty_precedes]
    by_cases emptyV : v.count = .lit 0
    · simp [ofWindow,windowsApart,emptyV,precedes_empty]
    have backward : ¬windowBefore v.start v.count u.start := by
      intro reverse
      cases vi : v.start
      case reg => simp [vi,windowBefore] at reverse
      cases ui : u.start
      case reg => simp [startsLE,wa,wb,ui,vi] at order
      cases count : v.count <;> simp [windowBefore,ui,vi,count,← UInt64.toNat_inj] at reverse emptyV
      simp [startsLE,wa,wb,ui,vi,UInt64.le_iff_toNat_le] at order
      omega
    simp [ofWindow,stop_start,windowsApart,emptyU,emptyV,backward]

def sweepOrder (backward : Bool) (a b : WindowActual) : Bool :=
  if backward then startsLE b a else startsLE a b

private theorem Boundary.fits_of {a b : WindowActual} (order : sweepOrder backward a b) :
    (ofWindow a.window backward).fits b.window backward ↔ windowsApart a.window b.window := by
  rw [fits_eq]
  cases backward
  · exact apart_iff order
  · rw [precedes_swap,windowsApart_comm]
    exact apart_iff order

private theorem byte_not_scalar {t : Ty} (h : t.isByteView) : t.isScalar = false := by
  unfold Ty.isByteView at h
  split at h <;> first | rfl | contradiction

private theorem WindowGroup.views_add_iff {all exclusive : Boundary} {a b : WindowActual}
    (same : a.slot = b.slot) (order : sweepOrder backward a b) (view : a.formal.isByteView) :
    (addView all exclusive a backward).accept b backward ↔
      (views all exclusive).accept b backward ∧ a.compatible b := by
  by_cases second : b.formal.isByteView
  · simp only [addView,accept,WindowActual.compatible,same,view,second,byte_not_scalar view,
      bne_self_eq_false,Bool.false_and,Bool.false_or,Bool.true_and]
    cases a.formal.byteCarrier == .bytes <;> cases b.formal.byteCarrier == .bytes <;>
      simp [Boundary.join_fits,Boundary.fits_of order]
  · simp [addView,accept,second]

/-- The group remembers compatibility with every visited operand, even after refusal. -/
private theorem WindowGroup.accept_add_iff {g : WindowGroup} {a b : WindowActual}
    (same : a.slot = b.slot) (order : sweepOrder backward a b) :
    (g.add a backward).accept b backward ↔ g.accept b backward ∧ a.compatible b := by
  cases g with
  | empty =>
    by_cases view : a.formal.isByteView
    · simp only [add,byte_not_scalar view,view,Bool.false_eq_true,if_false,if_true,views_add_iff same order view]
      simp [accept,Boundary.fits,WindowActual.compatible,same,view,byte_not_scalar view]
    · cases scalar : a.formal.isScalar <;> simp [add,accept,WindowActual.compatible,same,scalar,view]
  | scalars =>
    by_cases view : b.formal.isByteView
    · cases scalar : a.formal.isScalar <;> simp [add,accept,scalar,byte_not_scalar view]
    · cases scalar : a.formal.isScalar <;> simp [add,accept,WindowActual.compatible,same,scalar,view]
  | unique => simp [add,accept]
  | views all exclusive =>
    by_cases view : a.formal.isByteView
    · simp only [add,view,if_true,views_add_iff same order view]
    by_cases second : b.formal.isByteView
    · simp [add,accept,WindowActual.compatible,same,view,byte_not_scalar second]
    · simp [add,accept,view,second]

/-- Visiting one operand adds exactly its compatibility condition for each successor. -/
theorem insert_accept_iff (p : WindowIndex) {a b : WindowActual} (order : sweepOrder backward a b) :
    ((p.insert a.slot ((p.getD a.slot .empty).add a backward)).getD b.slot .empty).accept b backward ↔
      (p.getD b.slot .empty).accept b backward ∧ a.compatible b := by
  by_cases same : a.slot = b.slot
  · simp only [same,Std.HashMap.getD_insert_self]
    exact WindowGroup.accept_add_iff same order
  · simp [Std.HashMap.getD_insert,WindowActual.compatible,same,Ne.symm same]

private theorem sweepConflict_iff {p : WindowIndex} {xs : List WindowActual}
    (order : xs.Pairwise (fun a b => startsLE a b = true)) :
    sweepConflict p xs = none ↔ xs.Pairwise (fun a b => a.compatible b = true) ∧
      ∀ b ∈ xs, (p.getD b.slot .empty).accept b = true := by
  induction xs generalizing p with
  | nil => simp [sweepConflict]
  | cons a rest ih =>
    rw [sweepConflict, List.pairwise_cons, List.forall_mem_cons]
    by_cases accepted : (p.getD a.slot .empty).accept a
    · have step {b} (member : b ∈ rest) :=
        insert_accept_iff p (backward := false) (List.rel_of_pairwise_cons order member)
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
