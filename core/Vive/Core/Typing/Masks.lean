-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Masks.Graph
import Vive.Core.Check.Flow

/-! Reconstruct masks using the same owner order as admission. The proof
    reader can use arbitrary-precision packed bits for even the largest
    frame. Agreement concerns the queried bits, independent of encoding. -/
namespace Vive.Core.Typing.Masks

private def bits (test : SlotState → Bool) (cells : List SlotState) : Nat :=
  cells.foldr (fun s n => 2*n + (test s).toNat) 0

private theorem bit (xs : List SlotState) (f : SlotState → Bool) (i : Nat) :
    (bits f xs).testBit i = xs[i]?.any f := by
  induction xs generalizing i with
  | nil => simp [bits]
  | cons s rest ih =>
    change (2 * bits f rest + (f s).toNat).testBit i = _
    cases i with
    | zero => cases h : f s <;> simp [h,Nat.add_mod]
    | succ i =>
      have div : (2 * bits f rest + (f s).toNat) / 2 = bits f rest := by cases f s <;> simp <;> omega
      simpa only [Nat.testBit_succ,div,List.getElem?_cons_succ] using ih i

private def mask (test : SlotState → Bool) (row : Option Point) :=
  Occupancy.narrow (bits test ((row.map (·.frame)).getD #[]).toList)

private def onUnwind (s : SlotState) := occupied s || (s matches .partitioned _ true)

def infer (frames : Frames) (d : Proc) : Rows :=
  let t := frames.getD d.name #[]
  (t.map (mask occupied),.masks (Check.ownerOrder d d.slots.toArray) (t.map (mask onUnwind)))

private theorem order_nodup (d : Proc) : (Check.ownerOrder d d.slots.toArray).Nodup := by
  let f := fun (p : Slot × Nat) => if p.1.ty.owns then some p.2 else none
  have sub : ∀ xs : List (Slot × Nat), (xs.filterMap f).Sublist (xs.map Prod.snd) := by
    intro xs; induction xs with
    | nil => trivial
    | cons x xs ih =>
      by_cases owns : x.1.ty.owns
      · simpa [f,owns] using ih.cons₂ x.2
      simpa [f,owns] using ih.cons x.2
  have order : (d.slots.zipIdx.reverse.filterMap f).Nodup := by
    apply (sub _).nodup
    rw [List.map_reverse,List.zipIdx_map_snd]
    exact (List.reverse_perm _).nodup_iff.mpr (List.nodup_range' 1)
  unfold Check.ownerOrder; dsimp only
  split
  · exact (List.mergeSort_perm _ _).nodup_iff.mpr order
  · exact order

private theorem order_mem (d : Proc) (i : Nat) : i ∈ Check.ownerOrder d d.slots.toArray ↔
    i < d.slots.length ∧ (d.slots[i]?.getD default).ty.owns := by
  unfold Check.ownerOrder
  dsimp only; split <;> simp [List.mem_filterMap,List.mem_zipIdx_iff_getElem?]
  all_goals by_cases h : i < d.slots.length <;> simp [h, getElem?_neg]

private theorem row {n : Notes} (hit : n.point name pc = some s) :
    (n.frames.getD name #[])[pc]? = some (some s) := by
  unfold Notes.point at hit
  cases h : n.frames[name]? with
  | none => simp [h] at hit
  | some t =>
    simp only [Std.HashMap.getD_eq_getD_getElem?,h,Option.getD_some]
    cases key : t[pc]? <;> simp_all

theorem records {n : Notes} (present : n.point q.decl.name pc = some s) (scope : Flow.Scoped (env p q.decl n.plan) s) :
    Recorded (env p q.decl n.plan) (put (infer n.frames) q) pc s := by
  let over := put (infer n.frames) q
  let order := Check.ownerOrder q.decl q.decl.slots.toArray
  have occ : over.occupancy[pc]? = some (mask occupied (some s)) := by
    simp only [over,put,infer,Array.getElem?_map,row present,Option.map_some']
  have cleanup : over.unwindAt pc = order.filter (mask onUnwind (some s)).contains := by
    simp only [over,CheckedProc.unwindAt,CheckedProc.unwindAt?,put,infer,Cleanup.at?_masks,
      Array.getElem?_map,row present,Option.map_some',Option.getD_some,order]
  have size : s.frame.size = q.decl.slots.length := by simpa [env] using scope.1
  change Recorded _ over _ _
  refine ⟨by simp [occ],scope.1,?_,?_,?_⟩
  · rw [cleanup]; exact List.filter_sublist.nodup (order_nodup _)
  · intro i hi
    rw [cleanup] at hi
    rw [size]
    exact ((order_mem _ _).mp (List.mem_filter.mp hi).1).1
  rintro ⟨held,i⟩ hit
  have atPC := List.mem_zipIdx_iff_getElem?.mp hit
  have mark (test) : (mask test (some s)).contains i = test held := by
    change (bits test s.frame.toList).testBit i = _
    dsimp only at atPC
    simp only [bit,atPC,Option.any_some]
  have hi : i < q.decl.slots.length := by simpa [size] using List.snd_lt_of_mem_zipIdx hit
  refine ⟨fun k hk => ?_,by simp [CheckedProc.occupiedAt,occ,mark],?_⟩
  · rw [scope.1]
    exact scope.2 held (List.fst_mem_of_mem_zipIdx hit) k hk
  simp [cleanup,order,order_mem,mark,onUnwind,env,Env.ty,Env.slot,hi]
  intro _; rfl

/-- Reconstruction leaves calls and required fault disposal unchanged. -/
theorem restores (typed : WellTyped p root n) : WellTyped (mark p (infer n.frames)) root n := by
  apply preserves typed
  intro q mem _ pc _ s present old
  apply records (p := p) present
  refine ⟨old.2.1,fun held h k hk => ?_⟩
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp h
  rw [← old.2.1]
  exact (old.2.2.2.2 (held,i) (List.mem_zipIdx_iff_getElem?.mpr hit)).1 k hk

/-- With explicit contexts, the generated graph passes exactly when
    some encoding can make all operand, effect and mask rules hold. -/
theorem infer_iff : check (mark p (infer n.frames)) root n = .ok () ↔
    ∃ labels, WellTyped (mark p labels) root n := by
  rw [check_iff]
  exact ⟨fun ok => ⟨_,ok⟩,fun ⟨_,h⟩ => by simpa only [overwrites] using restores h⟩

/-- Logical agreement tolerates both packed and indexed encodings.
    Unwind entries are a duplicate-free set of slots. -/
def Matches (q r : CheckedProc) (pc : Nat) : Prop :=
  q.occupancy[pc]?.isSome ∧ (∀ i ∈ List.range q.decl.slots.length, q.occupiedAt pc i = r.occupiedAt pc i) ∧
    (q.unwindAt pc).Nodup ∧ q.unwindAt pc ⊆ r.unwindAt pc ∧ r.unwindAt pc ⊆ q.unwindAt pc

instance : Decidable (Matches q r pc) := by unfold Matches; infer_instance

def Agrees (p : Checked) (frames : Frames) : Prop :=
  ∀ q ∈ p.procs, body q → ∀ pc ∈ List.range q.code.size,
    (Notes.active {frames} q.decl.name pc) → Matches q (put (infer frames) q) pc

private theorem matches_iff (fresh : Recorded (env p q.decl plan) r pc s) :
    Matches q r pc ↔ Recorded (env p q.decl plan) q pc s := by
  constructor
  · rintro ⟨occupied,bits,distinct,left,right⟩
    refine ⟨occupied,fresh.2.1,distinct,fun _ h => fresh.2.2.2.1 _ (left h),?_⟩
    rintro ⟨state,i⟩ atI
    obtain ⟨live,old,owned⟩ := fresh.2.2.2.2 _ atI
    have bound : i < q.decl.slots.length := by
      simpa [fresh.2.1,env] using List.snd_lt_of_mem_zipIdx atI
    exact ⟨live,(bits i (List.mem_range.mpr bound)).trans old,
      ⟨fun h => owned.mp (left h),fun h => right (owned.mpr h)⟩⟩
  intro old
  obtain ⟨bits,owners⟩ := agrees old fresh
  exact ⟨old.1,fun i hi => bits i (by simpa [env] using hi),old.2.2.1,
    fun i hi => (owners i).mp hi,fun i hi => (owners i).mpr hi⟩

theorem original_iff (typed : WellTyped (mark p (infer n.frames)) root n) :
    WellTyped p root n ↔ Agrees p n.frames := by
  constructor
  · intro ok q member impl pc hi live
    obtain ⟨s,h⟩ := Option.isSome_iff_exists.mp (show n.active q.decl.name pc from live)
    have sites := (ok.atProc q member).2
    rw [if_pos impl] at sites
    have old := (sites.2.2 pc (List.mem_range.mp hi) s h).1
    exact (matches_iff (records h ((Flow.explicit ok member impl).scope pc hi s (by simp [h])))).mpr old
  intro matchAll
  apply unmark typed
  intro q hq impl pc hi s spec fresh
  exact (matches_iff fresh).mp (matchAll q hq impl pc (List.mem_range.mpr hi) (Option.isSome_iff_exists.mpr ⟨s,spec⟩))

private theorem production_order (run : Check.flow source d code quiet plan = .ok (cleanup,occupancy,forgets)) :
    ∃ rows, cleanup = .masks (Check.ownerOrder d d.slots.toArray) rows := by
  unfold Check.flow at run
  obtain ⟨_,_,out⟩ := Result.bind_ok run
  cases Except.ok.inj out
  exact ⟨_,rfl⟩

private theorem ordered (as bs : Array Occupancy) (ids : List Nat)
    (h : ∀ i, i ∈ ((Cleanup.masks ids as).at? pc).getD [] ↔ i ∈ ((Cleanup.masks ids bs).at? pc).getD []) :
    ((Cleanup.masks ids as).at? pc).getD [] = ((Cleanup.masks ids bs).at? pc).getD [] := by
  simp only [Cleanup.at?_masks] at *
  cases x : as[pc]? <;> cases y : bs[pc]? <;> simp [x,y] at *
  · exact h
  · exact h
  exact List.filter_congr fun i hi => by simpa [hi] using h i

/-- For the order emitted by source admission, set agreement implies
    literal agreement of the complete destructor sequence. -/
theorem admitted_order (run : Check.flow source q.decl q.code quiet plan = .ok (q.cleanup,q.occupancy,fs))
    (matchRows : Matches q (put (infer frames) q) pc) :
    q.unwindAt pc = (put (infer frames) q).unwindAt pc := by
  obtain ⟨rows,order⟩ := production_order run
  have h (i) : i ∈ q.unwindAt pc ↔ i ∈ (put (infer frames) q).unwindAt pc :=
    ⟨fun mem => matchRows.2.2.2.1 mem,fun mem => matchRows.2.2.2.2 mem⟩
  unfold CheckedProc.unwindAt CheckedProc.unwindAt? at *
  rw [order] at h ⊢
  exact ordered _ _ _ h

end Vive.Core.Typing.Masks
