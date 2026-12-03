-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Proof
import Vive.Core.StoredWordBounds

namespace Vive.Core.Loops.Lanes

variable {input : Inputs} {w : UInt64} {v : Value}

/-- Actual lane values and their stored-word bounds share expression indices. -/
structure Bounded (values : Array UInt64) (bounds : StoredWord.Bounds) : Prop where
  size_eq : values.size = bounds.size
  holds : ∀ i w, values[i]? = some w → w.toNat ≤ StoredWord.argBound bounds (.reg i)

theorem Bounded.push (old : Bounded values bounds) {w : UInt64} (fits : w.toNat ≤ cap) :
    Bounded (values.push w) (bounds.push (StoredWord.encode cap)) := by
  constructor
  · simpa using old.size_eq
  · intro i v atIndex
    rw [Array.getElem?_push] at atIndex
    simp only [StoredWord.argBound,Array.getElem?_push,← old.size_eq]
    split at atIndex <;> rename_i eq
    · subst i
      cases atIndex
      simpa using StoredWord.encode_bound fits (Nat.le_of_lt_succ w.toNat_lt)
    · simpa [eq,StoredWord.argBound] using old.holds i v atIndex

private theorem Value.bound_of_eval (v : Value) (bound : Bounded values bounds)
    (observed : v.eval? input values = some w) : w.toNat ≤ StoredWord.argBound bounds (v.boundArg bounds) := by
  cases v with
  | literal n => cases observed; exact Nat.le_refl _
  | input n => simpa [Value.boundArg,StoredWord.argBound,StoredWord.decode] using Nat.le_of_lt_succ w.toNat_lt
  | term i => exact bound.holds i w observed

private theorem Value.bound_literal (v : Value) (observed : v.eval? input values = some w)
    (literal : v.boundArg bounds = .lit k) : k = w := by
  cases v <;> simp [Value.boundArg,Value.eval?] at literal observed <;> exact literal.symm.trans observed

private theorem extent_bound (w : UInt64) : w.toNat ≤ StoredWord.wordMax :=
  Nat.le_of_lt_succ w.toNat_lt

private theorem minimum_eval (test : Test) (yes no : Value) (fits : test.isMinimum yes no = true) :
    ((Term.select test yes no).eval? input values).map UInt64.toNat = (do
      let a ← yes.eval? input values
      let b ← no.eval? input values
      return min a.toNat b.toNat) := by
  rcases test with ⟨cmp,x,y,taken⟩
  cases cmp <;> cases taken <;> simp [Test.isMinimum] at fits
  all_goals
    rcases fits with ⟨rfl,rfl⟩
    cases hx : yes.eval? input values <;> cases hy : no.eval? input values <;>
      simp [Term.eval?, Test.eval?, IR.Cmp.eval, hx, hy, Nat.min_def,
        UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le]
  all_goals
    rename_i a b
    by_cases h : a.toNat < b.toNat
    · simp [h,Nat.le_of_lt h,hx]
    · by_cases eq : a.toNat = b.toNat
      · simp [eq,h,hx,hy]
      · have gt : ¬a.toNat ≤ b.toNat := by omega
        simp [h,gt,hy]

theorem Term.bound_of_eval (term : Term) (bound : Bounded values bounds)
    (observed : term.eval? input values = some w) : w.toNat ≤ term.upperBound bounds := by
  cases term with
  | gather slot layout index =>
    cases h : gatherAddress? input values slot layout index with
    | none => simp [Term.eval?,h] at observed
    | some atView =>
      obtain ⟨view,i⟩ := atView
      simp [Term.eval?,h] at observed
      subst w
      exact UInt64.le_iff_toNat_le.mp (CopyBytes.value_fits view input.mem i.toNat layout)
  | read span =>
    cases h : span.address? input with
    | none => simp [Term.eval?,h] at observed
    | some atView =>
      obtain ⟨view,i⟩ := atView
      simp [Term.eval?,h] at observed
      subst w
      exact UInt64.le_iff_toNat_le.mp (CopyBytes.value_fits view input.mem i.toNat span.layout)
  | fromInt32 p signed x =>
    cases p
    · exact Term.fromInt32_bound observed
    · exact extent_bound w
  | truncInt32 p signed x =>
    cases signed
    · obtain ⟨z,fit,eq⟩ := Term.truncInt32_result observed
      simp [IEEE.fitsInt32] at fit
      have value := congrArg BitVec.toNat eq
      simp only [UInt64.toNat_toBitVec,BitVec.toNat_ofInt] at value
      change w.toNat ≤ 0xffffffff
      omega
    · exact extent_bound w
  | extent | truncWord => exact extent_bound w
  | scalar op => exact Term.scalar_bound op observed
  | zeros side x =>
    cases hx : x.eval? input values with
    | none => simp [Term.eval?,hx] at observed
    | some value =>
      simp [Term.eval?,hx] at observed
      subst w
      exact side.count_le value
  | magnitude x =>
    cases hx : x.eval? input values with
    | none => simp [Term.eval?,hx] at observed
    | some value =>
      simp [Term.eval?,hx] at observed
      subst w
      apply Nat.le_trans _ (x.bound_of_eval bound hx)
      unfold wordMagnitude
      split <;> simp only [UInt64.le_iff_toNat_le] at * <;> omega
  | binary op a b =>
    cases ha : a.eval? input values with
    | none => simp [Term.eval?,ha] at observed
    | some x =>
      cases hb : b.eval? input values with
      | none => simp [Term.eval?,ha,hb] at observed
      | some y =>
        simp [Term.eval?,ha,hb] at observed
        subst w
        exact StoredWord.binBound_sound (a.bound_of_eval bound ha) (b.bound_of_eval bound hb)
          (fun _ => a.bound_literal ha) (fun _ => b.bound_literal hb)
  | select test yes no =>
    by_cases isMin : test.isMinimum yes no = true
    · have result := congrArg (Option.map UInt64.toNat) observed
      rw [minimum_eval test yes no isMin] at result
      cases hy : yes.eval? input values with
      | none => simp [hy] at result
      | some y =>
        cases hn : no.eval? input values with
        | none => simp [hy,hn] at result
        | some n =>
          simp [hy,hn] at result
          have h₁ := yes.bound_of_eval bound hy
          have h₂ := no.bound_of_eval bound hn
          simp only [Term.upperBound,isMin,if_true]
          omega
    · simp only [Term.upperBound,isMin,Bool.false_eq_true,↓reduceIte]
      cases tested : test.eval? input values with
      | none => simp [Term.eval?,tested] at observed
      | some branch =>
        cases branch <;> simp [Term.eval?,tested] at observed
        · exact Nat.le_trans (no.bound_of_eval bound observed) (Nat.le_max_right ..)
        · exact Nat.le_trans (yes.bound_of_eval bound observed) (Nat.le_max_left ..)

private theorem fold_bounds (nodes : List Term) (initial : Bounded values bounds)
    (observed : nodes.foldlM (fun vs t => (t.eval? input vs).map vs.push) values = some out) :
    Bounded out (nodes.foldl (fun bs t => bs.push (StoredWord.encode (t.upperBound bs))) bounds) := by
  induction nodes generalizing values bounds with
  | nil => cases observed; exact initial
  | cons node rest ih =>
    cases next : node.eval? input values with
    | none => simp [List.foldlM,next] at observed
    | some w =>
      apply ih (initial.push (node.bound_of_eval initial next))
      simpa [List.foldlM,next] using observed

private theorem Body.values_bounded (body : Body) (got : body.values? input = some values) :
    Bounded values body.upperBounds := by
  rw [Body.values?,← Array.foldlM_toList] at got
  rw [Body.upperBounds,← Array.foldl_toList]
  exact fold_bounds body.terms.toList ⟨rfl,by simp⟩ got

/-- Every value supplied by a successfully prepared lane fits the cap used
    by native temporary sizing, comparison narrowing and grouped reduction. -/
theorem Body.prepared_bound (body : Body) (prepared : body.prepare? input = some values)
    (observed : v.eval? input values = some w) : w.toNat ≤ StoredWord.argBound body.upperBounds
      (v.boundArg body.upperBounds) := by
  have got := (Option.filter_eq_some.mp prepared).1
  exact v.bound_of_eval (body.values_bounded got) observed

/-- A fitted table extent covers every byte of the selected field. -/
theorem gather_fitted (bound : Bounded values bounds) (index : Value)
    (observed : index.eval? input values = some w)
    (fits : gatherExtent bounds layout index ≤ len) : w.toNat + layout.bytes ≤ len :=
  Nat.le_trans (Nat.add_le_add_right (index.bound_of_eval bound observed) layout.bytes) fits

private theorem Test.fitted_passes (test : Test) (bound : Bounded values bounds)
    (fit : test.fitted bounds = true) (got : test.eval? input values = some answer) : answer = true := by
  rcases test with ⟨cmp,left,right,takeTrue⟩
  cases takeTrue <;> cases cmp <;> cases right <;> simp [Test.fitted] at fit
  all_goals
    cases observed : left.eval? input values with
    | none => simp [Test.eval?,observed] at got
    | some w =>
      have h := left.bound_of_eval bound observed
      simp only [Test.eval?,observed,Option.bind_some] at got
      first
      | simpa [Value.eval?,IR.Cmp.eval,
          UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_lt h fit)] using got.symm
      | simpa [Value.eval?,IR.Cmp.eval,
          UInt64.le_iff_toNat_le.mpr (Nat.le_trans h fit)] using got.symm

/-- The scalar-order fitted map can omit an evaluated source predicate only
    when its shared word transfer proves that predicate selects continuation. -/
theorem Plan.fitted_test (plan : Plan p) (fit : plan.fittedMap = true) (member : test ∈ plan.body.tests)
    (computed : plan.body.values? input = some values) (got : test.eval? input values = some answer) :
    answer = true := by
  simp only [Plan.fittedMap,Bool.and_eq_true] at fit
  have fits := (Array.all_eq_true_iff_forall_mem.mp fit.2) test member
  rw [plan.bounds_eq] at fits
  exact test.fitted_passes (plan.body.values_bounded computed) fits got

/-- The actual per-reduction limit guards the total contribution, including
    the uncapped case where every contribution is known to be zero. -/
theorem Reduction.batch_fits (r : Reduction) (plan : Plan p) (add : r.op = .add) (narrow : bits < 64)
    (within : ∀ limit, r.lapLimit? plan bits = some limit → length ≤ limit) :
    length * r.upper plan < 2^bits := by
  by_cases empty : r.upper plan = 0
  · simpa [empty] using Nat.two_pow_pos bits
  · have same : (Combine.add == Combine.add) = true := rfl
    have laps := within ((2^bits-1)/r.upper plan) (by simp [Reduction.lapLimit?,add,same,narrow,empty])
    have bound := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero empty)).mp laps
    have positive := Nat.two_pow_pos bits
    omega

/-- Apply the concrete plan's contribution bound and cutoff to the 32-bit
    native partial. The word accumulator may already be near its wrap point. -/
theorem Reduction.flush32 (r : Reduction) (plan : Plan p) (add : r.op = .add) (words : List UInt64)
    (produced : ∀ w ∈ words, ∃ input values, plan.body.prepare? input = some values ∧
      r.value.eval? input values = some w)
    (within : ∀ limit, r.lapLimit? plan 32 = some limit → words.length ≤ limit) (initial : UInt64) :
    initial + (words.foldl (fun (x : UInt32) y => x+y.toUInt32) 0).toUInt64 =
      words.foldl (· + ·) initial := by
  apply flush_sum32 words initial (cap := r.upper plan)
  · intro w member
    obtain ⟨input,values,ready,got⟩ := produced w member
    rw [Reduction.upper,plan.bounds_eq]
    exact plan.body.prepared_bound ready got
  · exact r.batch_fits plan add (by decide : 32 < 64) within

end Vive.Core.Loops.Lanes
