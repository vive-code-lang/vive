-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Liveness.Input
import ViveProofs.Cost.Memoization

/-! The forward position pass accumulates occupancy from each incoming
    edge before recording scoped reads. A site can expand at most
    once for its initial state and once per newly available position. -/
namespace ViveProofs.Cost.Liveness.Positions

open Vive.Core Check.LoanLiveness Check.LoanLiveness.Positions
open Vive.Analysis.Worklist (Visitor Run Front)
open Bits (Inside Subset)

private def mark (keep : Slot → Nat → Bool) (b : Nat) (x : Slot × Nat) :=
  if keep x.1 x.2 then b ||| (1 <<< x.2) else b

private theorem picked (keep : Slot → Nat → Bool) (xs : List (Slot × Nat)) (start i : Nat) :
    (xs.foldl (mark keep) start).testBit i ↔ start.testBit i ∨ ∃ s, (s,i) ∈ xs ∧ keep s i := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨s,j⟩
    rw [List.foldl_cons,ih]
    simp only [mark,List.mem_cons,Prod.mk.injEq,or_and_right,exists_or]
    by_cases hit : keep s j <;> by_cases same : i = j <;>
      simp only [hit,Bool.false_eq_true,↓reduceIte,Bits.addBit,same] <;> simp_all

theorem select_iff (slots : Array Slot) (mask i : Nat) :
    (select slots mask).testBit i ↔
      ∃ s, (s,i) ∈ slots.toList.zipIdx ∧ mask.testBit i ∧ ¬s.ty.isLoan ∧ s.origins.isSome := by
  have eq := picked (fun s i => s.origins.isSome && !s.ty.isLoan && mask.testBit i) slots.toList.zipIdx 0 i
  rw [List.foldl_eq_foldlM] at eq
  change (select slots mask).testBit i ↔ _ at eq
  simpa [and_assoc,and_left_comm,and_comm] using eq

theorem entry_iff (d : Proc) (mask i : Nat) :
    (entry d mask).testBit i ↔ ∃ s, (s,i) ∈ d.args.zipIdx ∧ s.live ∧ mask.testBit i := by
  have eq := picked (fun s i => s.live && mask.testBit i) d.args.zipIdx 0 i
  change (entry d mask).testBit i ↔ _ at eq
  simpa using eq

theorem select_sub (slots mask) : Subset (select slots mask) mask := by
  intro i hi
  obtain ⟨_,_,h,_⟩ := (select_iff ..).mp hi
  exact h

theorem entry_sub (d mask) : Subset (entry d mask) mask := by
  intro i hi
  obtain ⟨_,_,_,h⟩ := (entry_iff ..).mp hi
  exact h

theorem after_iff (mask before e i) : (after mask before e).testBit i ↔
    (before.testBit i ∧ ¬e.written.testBit i) ∨ (mask.testBit i ∧ e.live.testBit i) := by
  simp [after,without_iff]

private theorem carried (bits : Subset current mask) (e : Edge) : Subset (after mask current e) mask :=
  fun i h => ((after_iff ..).mp h).elim (fun ⟨yes,_⟩ => bits i yes) And.left

theorem sent (c : Projection) (pc current rest) : c.send pc current rest = c.send pc current [] ++ rest := by
  unfold Projection.send
  split <;> simp
  split <;> simp

def targets (c : Projection) (pc : Nat) := c.code[pc]!.successors.reverse

private theorem selected (c : Projection) (ok : Feasible c.can) (pc current) :
    ((c.send pc current []).map Prod.fst).Sublist (targets c pc) := by
  unfold Projection.send targets
  cases c.code[pc]! <;> simp [Instr.successors,Instr.edges]
  rename_i op yes no
  by_cases h : c.can op
  · simp [h,ok _ h]
  cases op.canTakeFailure <;> simp [h]

private theorem forwarded (c : Projection) (pc) (small : Subset current c.mask) :
    ∀ y ∈ c.send pc current [], Subset y.2 c.mask := by
  unfold Projection.send
  split <;> simp [small]
  split <;> simp [carried small]
  rintro _ _ (⟨_,rfl⟩|⟨_,rfl⟩) <;> exact carried small _

abbrev Visit := Front Arrival Table

def visit (c : Projection) : Visitor Arrival Table := fun x xs s => .ok (c.advance x xs s)

private theorem result (run : Run (visit c) todo state xs out) : out = .ok (c.walk todo state) := by
  induction run with
  | empty => rw [Projection.walk]
  | failed e => contradiction
  | step ok _ ih =>
    have next := Except.ok.inj ok
    rw [Projection.walk,next]
    exact ih

def state (c : Projection) (s : Table) :=
  s.size = c.code.size ∧ ∀ i < s.size, Subset (s[i]!.getD 0) c.mask

def count (c : Projection) (width : Nat) := Bits.count width c.mask

def rank (c : Projection) (width : Nat) (s : Table) (pc : Nat) :=
  match s[pc]! with
  | none => count c width + 1
  | some x => count c width - Bits.count width x

def graph (c : Projection) (width : Nat) : Memoization.Graph Arrival Table :=
  { size := c.code.size, targets := targets c, pc := Prod.fst, keeps := fun _ => true,
    rank := rank c width, height := count c width+1,
    valid := fun x => Subset x.2 c.mask, state := state c }

structure Ready (c : Projection) (width : Nat) : Prop where
  entry : 0 < c.code.size
  indices : Targets c.code
  widths : c.info.size = c.code.size
  mask : Inside width c.mask
  can : Feasible c.can

theorem put (s : Table) (pc : Nat) (x : Nat) (hi : pc < s.size) :
    (s.set! pc (some x))[pc]! = some x := by simp [getElem!_def,Array.set!,hi]

theorem other (s : Table) (pc i x : Nat) (ne : i ≠ pc) :
    (s.set! pc (some x))[i]! = s[i]! := by
  simp [getElem!_def,Array.set!,Array.getElem?_setIfInBounds,Ne.symm ne]

private theorem union (a : Subset x m) (b : Subset y m) : Subset (x ||| y) m := by
  simpa using a.union b

private theorem left (x y : Nat) : Subset x (x ||| y) := by
  intro i h; simp [h]

private theorem changed (r : Ready c width) (pc : Nat) (s : Table) (here : pc < s.size)
    (fits : Subset x c.mask) (ne : s[pc]! ≠ some x) (inc : Subset (s[pc]!.getD 0) x) :
    rank c width (s.set! pc (some x)) pc < rank c width s pc := by
  unfold rank
  rw [put _ _ _ here]
  have max := Bits.count_mono fits width
  cases h : s[pc]! with
  | none =>
    change Bits.count width c.mask - Bits.count width x < Bits.count width c.mask + 1
    omega
  | some old =>
    simp only [h,Option.getD_some] at inc
    have grow := Bits.count_strict (r.mask.subset fits) inc (fun eq => ne (eq ▸ h))
    change Bits.count width c.mask - Bits.count width x < Bits.count width c.mask - Bits.count width old
    omega

private theorem updated (s : Table) (old : state c s) (hi : pc < s.size) (val : Subset x c.mask) :
    state c (s.set! pc (some x)) := by
  refine ⟨by simpa using old.1,fun i e => ?_⟩
  by_cases eq : i = pc
  · subst i; rw [put _ _ _ hi]; exact val
  rw [other _ _ _ _ eq]; exact old.2 i (by simpa using e)

private theorem conforms (r : Ready c width) : (graph c width).Conforms (visit c) := by
  rintro ⟨pc,incoming⟩ rest s todo next ⟨here,arrived⟩ hold eq
  change state c s at hold
  change pc < c.code.size at here
  have hi : pc < s.size := hold.1.symm ▸ here
  let old := s[pc]!
  let value := old.getD 0 ||| incoming
  have valid : Subset value c.mask := union (hold.2 pc hi) arrived
  change Except.ok (if old == some value then (rest,s) else
    (c.send pc value rest,s.set! pc (some value))) = .ok (todo,next) at eq
  by_cases steady : old = some value
  · simp [steady] at eq
    exact .inl ⟨eq.1.symm,eq.2.symm⟩
  simp only [beq_iff_eq,if_neg steady,Except.ok.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  have select_ := selected c r.can pc value
  right
  refine ⟨_,List.Perm.of_eq (sent c pc value rest),updated s hold hi valid,?_,select_,?_,?_⟩
  · intro y mem
    have dst := select_.subset (List.mem_map.mpr ⟨y,mem,rfl⟩)
    exact ⟨r.indices pc here y.1 (List.mem_reverse.mp dst),forwarded c pc valid y mem⟩
  · exact fun _ => changed r pc s hi valid steady (left _ _)
  · intro j diff
    change rank c width _ j ≤ rank c width _ j
    simp only [rank,other s pc j value diff,Nat.le_refl]

def initial (c : Projection) (d : Proc) : Arrival := (0,entry d c.mask)

def empty (c : Projection) : Table := Array.replicate c.code.size none

def limit (c : Projection) (width : Nat) :=
  1 + (count c width + 1) * Backward.edges c.code.size (targets c)

def peak (c : Projection) (width : Nat) :=
  1 + (count c width + 1) * Worklist.total c.code.size fun pc => (targets c pc).length - 1

structure Certificate (c : Projection) (d : Proc) (width : Nat) (xs : List Visit) : Prop where
  trace : Run (visit c) [initial c d] (empty c) xs (.ok (c.solve d))
  visits : xs.length ≤ limit c width
  pending : ∀ v ∈ xs, v.rest.length + 1 ≤ peak c width
  fronts : ∀ v ∈ xs, state c v.state ∧ ∀ x ∈ v.input :: v.rest, x.1 < c.code.size ∧ Subset x.2 c.mask
  solution : state c (c.solve d)

/-- Each PC can expand once for its first arrival and once for
    each additional position bit. The visit count includes repeats. -/
theorem projected (c : Projection) (ok : Ready c width) (d : Proc) : ∃ xs, Certificate c d width xs := by
  let g := graph c width
  have sp : g.Sparse := by simp [Memoization.Graph.Sparse,g,graph]
  have start : g.Ready (initial c d) := ⟨ok.entry,entry_sub d c.mask⟩
  have valid : g.state (empty c) := by
    change state c (empty c)
    refine ⟨by simp [empty],fun i hi => ?_⟩
    have bound : i < c.code.size := by simpa [empty] using hi
    simp [empty,getElem!_def,Array.getElem?_replicate,bound]
  have cost : ∀ i, g.keeps i → g.rank (empty c) i ≤ g.height := by
    intro i _
    change rank c width (empty c) i ≤ count c width + 1
    unfold rank
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_succ _)
  have step := conforms ok
  obtain ⟨xs,trace,time,room⟩ := Memoization.bounded sp (Nat.zero_lt_succ _) step rfl start valid cost
  rw [result trace] at trace
  obtain ⟨visits,done⟩ := Memoization.states step valid (by simpa using start) trace
  exact ⟨xs,trace,time,room,visits,done _ rfl⟩

def projection (a : Input) : Projection :=
  ⟨a.can,select a.slots a.tracked,a.code,a.raw⟩

theorem projection_ready {a : Input} (ok : Liveness.Ready a.problem a.width) (entry_ : 0 < a.code.size) :
    Ready (projection a) a.width :=
  ⟨entry_,ok.edges,a.info_size.symm.trans ok.widths,a.tracked_inside.subset (select_sub _ _),ok.refusal⟩

theorem projected_bound (a : Input) :
    limit (projection a) a.width ≤ 1 + (a.population + 1) * Backward.edges a.code.size a.problem.reads := by
  have sub := Bits.count_mono (select_sub a.slots a.tracked) a.width
  have edges : Backward.edges (projection a).code.size (targets (projection a)) =
      Backward.edges a.code.size a.problem.reads := by
    unfold Backward.edges
    exact Worklist.total_congr (fun _ _ => List.length_reverse)
  rw [limit,edges]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ sub)) _

def recorded (c : Projection) (d : Proc) :=
  c.info.mapIdx fun pc u => {u with read := u.read ||| (c.solve d)[pc]!.getD 0}

theorem output (a : Input) : a.positioned =
    if (projection a).mask == 0 then a.raw else recorded (projection a) a.decl := rfl

/-- The empty mask bypasses the worklist. -/
def Applied (a : Input) :=
  let c := projection a
  (c.mask = 0 ∧ a.positioned = a.raw) ∨
    c.mask ≠ 0 ∧ a.positioned = recorded c a.decl ∧ ∃ xs, Certificate c a.decl a.width xs

theorem applied {a : Input} (ok : Liveness.Ready a.problem a.width) (entry_ : 0 < a.code.size) : Applied a := by
  by_cases skip : (projection a).mask = 0
  · exact .inl ⟨skip,by simp [output,skip]⟩
  exact .inr ⟨skip,by simp [output,skip],projected _ (projection_ready ok entry_) _⟩

end ViveProofs.Cost.Liveness.Positions
