-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Transfer
import Vive.Core.Optimize.Loops.Lanes.Proof
import Vive.Core.Optimize.Loops.Lanes.WordProof
import Vive.Core.StoredWord.Scalar.Proof
import Vive.Core.ReferenceFacts
import Vive.Core.CopyBytes.Fields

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
      simpa using StoredWord.encode_bound fits (StoredWord.word_le_max w)
    · simpa [eq,StoredWord.argBound] using old.holds i v atIndex

theorem Value.bound_of_eval (v : Value) (bound : Bounded values bounds)
    (observed : v.eval? input values = some w) : w.toNat ≤ StoredWord.argBound bounds (v.boundArg bounds) := by
  cases v with
  | literal n => cases observed; exact Nat.le_refl _
  | input n => simpa [Value.boundArg,StoredWord.argBound,StoredWord.decode] using StoredWord.word_le_max w
  | term i => exact bound.holds i w observed

private theorem Value.bound_literal (v : Value) (observed : v.eval? input values = some w)
    (literal : v.literal? = some k) : k = w := by
  cases v <;> simp [Value.literal?,Value.eval?] at literal observed <;> exact literal.symm.trans observed

/-- Sign extension by subtracting the carrier size times the high bit
    produces a representable signed value. Its magnitude is the unsigned
    minimum of the original word and its masked wrapping negation. -/
theorem carrier_magnitude (x : UInt64) (w : Nat)
    (width : w = 8 ∨ w = 16 ∨ w = 32) (fit : x.toNat < 2^w) :
    let signed := (x.toNat : Int) - (x.toNat >>> (w - 1)) * (2^w : Nat)
    let half := (2^(w - 1) : Int)
    signed ≥ -half ∧ signed < half ∧
      min x.toNat (((0 - x) &&& UInt64.ofNat (2^w - 1)).toNat) = signed.natAbs := by
  dsimp only
  have mask : (UInt64.ofNat (2^w - 1)).toNat = 2^w - 1 := by
    rcases width with h | h | h <;> subst w <;> decide
  rw [UInt64.toNat_and, mask, Nat.and_two_pow_sub_one_eq_mod,
      UInt64.toNat_sub, UInt64.toNat_zero, Nat.shiftRight_eq_div_pow]
  rcases width with h | h | h <;> subst w <;> omega

/-- The doubled high bit does not contribute to the low 32 bits. -/
theorem low_word_extension (x v : UInt64) :
    let bit := v &&& 0x80000000
    ((x - (bit + bit)) &&& 0xffffffff) = (x &&& 0xffffffff) := by
  have h : (v.toNat &&& 2^31) % 2^31 = 0 := by rw [Nat.and_mod_two_pow]; simp
  have sm : v.toNat &&& 2^31 < 2^32 := Nat.and_lt_two_pow _ (by decide)
  have alt : v.toNat &&& 2147483648 = 0 ∨ v.toNat &&& 2147483648 = 2147483648 := by
    change (v.toNat &&& 2147483648) % 2147483648 = 0 at h
    change v.toNat &&& 2147483648 < 4294967296 at sm
    omega
  have mask : ∀ n : Nat, n &&& 4294967295 = n % 2^32 :=
    fun n => Nat.and_two_pow_sub_one_eq_mod n 32
  dsimp only
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_and, UInt64.toNat_add, UInt64.toNat_sub,
      show (0x80000000 : UInt64).toNat = 2147483648 from rfl,
      show (0xffffffff : UInt64).toNat = 4294967295 from rfl, mask]
  rcases alt with a | a <;> rw [a] <;> omega

private theorem minimum_eval (test : Test) (yes no : Value) (fits : test.isMinimum yes no = true) :
    ((Term.select test yes no).eval? input values).map UInt64.toNat = (do
      let a ← yes.eval? input values
      let b ← no.eval? input values
      return min a.toNat b.toNat) := by
  have matchResult : test.extremum? yes no = some .least := by simp [Test.extremum?,fits]
  rw [test.extremum_eval yes no matchResult]
  cases yes.eval? input values <;> cases no.eval? input values <;> simp

/-- Every required span has a representable address at the current lane. -/
def liveSpans (input : Inputs) (spans : List Span) : Prop :=
  ∀ s ∈ spans, (s.address? input).isSome

theorem Span.index_bound (s : Span) (live : (s.address? input).isSome) :
    ∃ origin cursor, s.base.elim (some 0) input.origin? = some origin ∧
      input.word s.cursor = some cursor ∧ s.indexAt origin.toNat cursor.toNat < UInt64.size := by
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp live
  simp only [Span.address?,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some] at hit
  obtain ⟨view,_,origin,base,cursor,slot,_,extent,_⟩ := hit
  refine ⟨origin,cursor,base,slot,?_⟩
  by_cases ok : s.indexAt origin.toNat cursor.toNat < UInt64.size
  · exact ok
  · simp [ok,guard] at extent

private theorem Span.cursorCap_fits (s : Span) (live : (s.address? input).isSome)
    (word : input.word i = some w) : w.toNat ≤ s.cursorCap i := by
  unfold Span.cursorCap
  split
  · rename_i scale
    simp only [Bool.and_eq_true,beq_iff_eq] at scale
    obtain ⟨origin,_,_,slot,inside⟩ := s.index_bound live
    simp only [scale.1,word,Option.some.injEq] at slot
    rw [← slot] at inside
    simp only [Span.indexAt,scale.2,Nat.div_one] at inside
    apply (Nat.le_div_iff_mul_le s.scaleFits.1).mpr
    rw [Nat.mul_comm]
    dsimp [StoredWord.wordMax, UInt64.size] at *
    omega
  · exact StoredWord.word_le_max w

theorem Value.capIn_of_eval (v : Value) (fits : liveSpans input spans)
    (bound : Bounded values bounds) (observed : v.eval? input values = some w) :
    w.toNat ≤ v.capIn bounds spans := by
  cases v with
  | literal k => cases observed; exact Nat.le_refl _
  | term k => exact bound.holds k w observed
  | input i =>
    change input.word i = some w at observed
    induction spans with
    | nil => exact StoredWord.word_le_max w
    | cons s rest ih =>
      exact Nat.le_min.mpr ⟨s.cursorCap_fits (fits s (by simp)) observed,
        ih (fun t member => fits t (.tail _ member))⟩

def Inputs.limits (input : Inputs) (limit : Nat → Nat) :=
  ∀ i w, input.word i = some w → w.toNat ≤ limit i

theorem Value.boundWith_of_eval (v : Value) (bound : Bounded values bounds)
    (known : input.limits limit) (observed : v.eval? input values = some w) :
    w.toNat ≤ v.boundWith bounds limit := by
  cases v with
  | literal k => exact (Value.literal k).bound_of_eval bound observed
  | term i => exact (Value.term i).bound_of_eval bound observed
  | input i => exact known i w observed

/-- The helper's finite image supplies the checked result for every
    lane whose computed key satisfies its inferred cap. -/
theorem Term.imageRead_of_cap (index : Value) (dst : IntRep) (bound : Bounded values bounds)
    (key : index.eval? input values = some ordinal) (range : index.capIn bounds [] < count)
    (entry : input.image? source ordinal.toNat = some row) (fit : row.toNat ≤ dst.upper.toNat) :
    (Term.imageRead source count dst index).eval? input values = some row := by
  have live : liveSpans input [] := by simp [liveSpans]
  have small := Nat.lt_of_le_of_lt (index.capIn_of_eval live bound key) range
  simp [Term.eval?,key,entry,small,fit]

open Reference.FrameOccupancy.Composition (resident)

section
open Reference

private theorem borrowResident {s : Slots} {v : Reference.Value} (r : readArg s key = .ok n)
    (h : liveAt s slot = .ok store) (cell : resident store n.toNat = some v) :
    runOp policy s mem (.borrowCell loan slot key) = .ok ⟨true,s.set! loan (some (.reference v)),mem⟩ := by
  cases store <;> simp_all [resident, runOp, bind,Except.bind,pure,Except.pure]
  case reference obj => cases obj <;> simp_all [resident]

/-- The operand represented by a table image is exactly the integer copied
    by the source cell loan. Only the destination survives its final drop. -/
theorem Inputs.cell_trace (input : Inputs) (keyValue : readArg input.slots key = .ok keyBits)
    (hit : input.image? (.cells slot) keyBits.toNat = some w) (valid : loan < input.slots.size) (apart : dst ≠ loan) :
    ∃ cell, cellBits? cell = some w ∧
      let held := input.slots.set! loan (some (.reference cell))
      let copied := held.set! dst (some cell)
      runOp policy input.slots input.mem (.borrowCell loan slot key) = .ok ⟨true,held,input.mem⟩ ∧
      runOp policy held input.mem (.scalar dst (.project loan ⟨true,[]⟩)) = .ok ⟨true,copied,input.mem⟩ ∧
      runOp policy copied input.mem (.drop loan) = .ok ⟨true,copied.set! loan none,input.mem⟩ := by
  simp only [Inputs.image?, bind,Option.bind_eq_some] at hit
  obtain ⟨store,live,cell,h,bits⟩ := hit
  have same : liveAt input.slots slot = .ok store := by
    cases read : liveAt input.slots slot <;> simp_all [Except.toOption]
  have borrow := borrowResident (loan := loan) (policy := policy) (mem := input.mem) keyValue same h
  refine ⟨cell,bits,borrow,?_,?_⟩
  · simp only [runOp, scalarResult,readPlace,readRoot,readFields,liveAt_set_self valid,bind,Except.bind,pure,Except.pure]
    simp [bind,Except.bind,pure,Except.pure]
  · simp only [runOp,liveAt_set_other apart,liveAt_set_self valid,release,bind,Except.bind,pure,Except.pure]

end

/-- Each represented input may use its own upper bound. -/
theorem Term.boundWith_of_eval (term : Term) (bound : Bounded values bounds)
    (known : input.limits limit) (observed : term.eval? input values = some w) :
    w.toNat ≤ term.boundWith bounds limit := by
  cases term with
  | imageRead name count dst index =>
    simp only [Term.eval?, bind, Option.bind_eq_some] at observed
    obtain ⟨ordinal, _, row, _, h⟩ := observed
    split at h
    · rename_i inRange
      cases h
      exact inRange.2
    · cases h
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
    cases signed
    · cases p <;> exact Term.fromInt32_unsigned_bound observed
    cases p
    · exact Term.fromInt32_bound observed
    · exact StoredWord.word_le_max w
  | trunc p kind x =>
    cases kind
    case u32 =>
      obtain ⟨z,fit,eq⟩ := Term.trunc_result observed
      change 0 ≤ z ∧ z < 2^32 at fit
      have value := congrArg BitVec.toNat eq
      simp only [UInt64.toNat_toBitVec,BitVec.toNat_ofInt] at value
      change w.toNat ≤ 0xffffffff
      omega
    all_goals exact StoredWord.word_le_max w
  | extent => exact StoredWord.word_le_max w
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
      apply Nat.le_trans _ (x.boundWith_of_eval bound known hx)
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
        exact StoredWord.binaryUpper_sound (a.boundWith_of_eval bound known ha) (b.boundWith_of_eval bound known hb)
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
          have h₁ := yes.boundWith_of_eval bound known hy
          have h₂ := no.boundWith_of_eval bound known hn
          simp only [Term.boundWith,isMin,if_true]
          omega
    · simp only [Term.boundWith,isMin,Bool.false_eq_true,↓reduceIte]
      cases tested : test.eval? input values with
      | none => simp [Term.eval?,tested] at observed
      | some branch =>
        cases branch <;> simp [Term.eval?,tested] at observed
        · exact Nat.le_trans (no.boundWith_of_eval bound known observed) (Nat.le_max_right ..)
        · exact Nat.le_trans (yes.boundWith_of_eval bound known observed) (Nat.le_max_left ..)

theorem Term.bound_of_eval (term : Term) (bound : Bounded values bounds)
    (observed : term.eval? input values = some w) (spans : List Span := [])
    (fits : liveSpans input spans := by simp [liveSpans]) : w.toNat ≤ term.upperBound bounds spans :=
  term.boundWith_of_eval bound (fun i _ h => (Value.input i).capIn_of_eval fits bound h) observed

private theorem fold_bounds (known : input.limits limit) (nodes : List Term) (initial : Bounded values bounds)
    (observed : nodes.foldlM (fun vs t => (t.eval? input vs).map vs.push) values = some out) :
    Bounded out (nodes.foldl (fun bs t => bs.push (StoredWord.encode (t.boundWith bs limit))) bounds) := by
  induction nodes generalizing values bounds with
  | nil => cases observed; exact initial
  | cons node rest ih =>
    cases next : node.eval? input values with
    | none => simp [List.foldlM,next] at observed
    | some w =>
      apply ih (initial.push (node.boundWith_of_eval initial known next))
      simpa [List.foldlM,next] using observed

theorem Body.values_bounded (body : Body) (got : body.values? input = some values)
    (spans : List Span := []) (fits : liveSpans input spans := by simp [liveSpans]) :
    Bounded values (body.upperBounds spans) := by
  rw [Body.values?,← Array.foldlM_toList] at got
  rw [Body.upperBounds_eq,← Array.foldl_toList]
  apply fold_bounds _ body.terms.toList ⟨rfl,by simp⟩ got
  intro i x seen
  exact Value.capIn_of_eval (.input i) fits (values := #[]) (bounds := #[]) ⟨rfl,by simp⟩ seen

theorem Body.values_bounded_with (body : Body) (known : input.limits limit) (got : body.values? input = some values) :
    Bounded values (body.upperWith limit) := by
  rw [Body.values?,← Array.foldlM_toList] at got
  rw [Body.upperWith,Array.size_empty,← Array.foldl_toList]
  exact fold_bounds known body.terms.toList ⟨rfl,by simp⟩ got

theorem fold_push_size (xs : List Term) (f : Array α → Term → α) (bs : Array α) :
    (xs.foldl (fun old t => old.push (f old t)) bs).size = bs.size + xs.length := by
  induction xs generalizing bs with
  | nil => simp
  | cons h t ih =>
    rw [List.foldl_cons,ih]
    simp only [Array.size_push,List.length_cons]
    omega

/-- Each term contributes one fact. Resume at the first unexamined term. -/
theorem fold_push_resume (xs ys : Array Term) (step : Array α → Term → α) :
    let f := fun (bs : Array α) t => bs.push (step bs t)
    (xs ++ ys).foldl f (xs.foldl f #[]) (xs.foldl f #[]).size = (xs ++ ys).foldl f #[] := by
  dsimp only
  have full : (xs.foldl (fun bs t => bs.push (step bs t)) #[]).size = xs.size := by
    rw [← Array.foldl_toList,fold_push_size]
    simp
  rw [full, Array.foldl_append, Array.foldl_eq_foldlM, Array.foldlM_start_stop,
    Array.size_append, Array.extract_append_right, ← Array.foldl_eq_foldlM]
  simp

/-- A helper may append terms to an already bounded prefix. Resuming the
    calculation gives the same bounds as starting at the first term. -/
theorem Body.upperWith_append (body joined : Body) (next : Array Term) (limit : Nat → Nat)
    (extend : joined.terms = body.terms ++ next) :
    joined.upperWith limit (body.upperWith limit) = joined.upperWith limit := by
  unfold Body.upperWith
  rw [extend]
  exact fold_push_resume body.terms next (fun bs t => StoredWord.encode (t.boundWith bs limit))

/-- Every value supplied by a successfully prepared lane fits the cap used
    by native temporary sizing, comparison narrowing and grouped reduction. -/
theorem Body.prepared_bound (body : Body) (prepared : body.prepare? input = some values)
    (observed : v.eval? input values = some w) : w.toNat ≤ StoredWord.argBound body.upperBounds
      (v.boundArg body.upperBounds) := by
  have got := (Option.filter_eq_some.mp prepared).1
  exact v.bound_of_eval (body.values_bounded got) observed

/-- A retained word with a zero upper bound is exactly zero on every
    active lane, including the one that supplies the final writeback. -/
theorem Body.fitted_zero (body : Body) (physical : liveSpans input body.fittedSpans)
    (computed : body.values? input = some values) (observed : (Value.term i).eval? input values = some w)
    (bound : StoredWord.argBound (body.upperBounds body.fittedSpans) (.reg i) = 0) : w = 0 := by
  have cap := (Value.term i).bound_of_eval (body.values_bounded computed _ physical) observed
  simp only [Value.boundArg, bound] at cap
  exact UInt64.toNat_inj.mp (Nat.le_zero.mp cap)

/-- A fitted table extent covers every byte of the selected field. -/
theorem gather_fitted (bound : Bounded values bounds) (index : Value)
    (observed : index.eval? input values = some w)
    (fits : gatherExtent bounds layout index ≤ len) : w.toNat + layout.bytes ≤ len :=
  Nat.le_trans (Nat.add_le_add_right (index.bound_of_eval bound observed) layout.bytes) fits

end Vive.Core.Loops.Lanes
