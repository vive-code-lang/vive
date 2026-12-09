-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Proof
import Vive.Core.StoredWordBounds
import Vive.Core.ReferenceFacts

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
    (literal : v.literal? = some k) : k = w := by
  cases v <;> simp [Value.literal?,Value.eval?] at literal observed <;> exact literal.symm.trans observed

private theorem extent_bound (w : UInt64) : w.toNat ≤ StoredWord.wordMax :=
  Nat.le_of_lt_succ w.toNat_lt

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

private theorem Span.index_bound (s : Span) (live : (s.address? input).isSome) :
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
  · exact extent_bound w

private theorem Value.capIn_of_eval (v : Value) (fits : liveSpans input spans)
    (bound : Bounded values bounds) (observed : v.eval? input values = some w) :
    w.toNat ≤ v.capIn bounds spans := by
  cases v with
  | literal k => cases observed; exact Nat.le_refl _
  | term k => exact bound.holds k w observed
  | input i =>
    change input.word i = some w at observed
    induction spans with
    | nil => exact extent_bound w
    | cons s rest ih =>
      exact Nat.le_min.mpr ⟨s.cursorCap_fits (fits s (by simp)) observed,
        ih (fun t member => fits t (.tail _ member))⟩

def Inputs.limits (input : Inputs) (limit : Nat → Nat) :=
  ∀ i w, input.word i = some w → w.toNat ≤ limit i

private theorem Value.boundWith_of_eval (v : Value) (bound : Bounded values bounds)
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
    · exact extent_bound w
  | trunc p kind x =>
    cases kind
    case u32 =>
      obtain ⟨z,fit,eq⟩ := Term.trunc_result observed
      change 0 ≤ z ∧ z < 2^32 at fit
      have value := congrArg BitVec.toNat eq
      simp only [UInt64.toNat_toBitVec,BitVec.toNat_ofInt] at value
      change w.toNat ≤ 0xffffffff
      omega
    all_goals exact extent_bound w
  | extent => exact extent_bound w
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

private theorem Body.values_bounded (body : Body) (got : body.values? input = some values)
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

/-- A helper may append terms to an already bounded prefix. Resuming the
    calculation gives the same bounds as starting at the first term. -/
theorem Body.upperWith_append (body joined : Body) (next : Array Term) (limit : Nat → Nat)
    (extend : joined.terms = body.terms ++ next) :
    joined.upperWith limit (body.upperWith limit) = joined.upperWith limit := by
  let f := fun (bs : StoredWord.Bounds) (node : Term) =>
    bs.push (StoredWord.encode (node.boundWith bs limit))
  have size (xs : List Term) (bs : StoredWord.Bounds) :
      (xs.foldl f bs).size = bs.size + xs.length := by
    induction xs generalizing bs with
    | nil => simp
    | cons h t ih =>
      rw [List.foldl_cons,ih]
      simp only [f,Array.size_push,List.length_cons]
      omega
  have full : (body.terms.foldl f #[]).size = body.terms.size := by
    rw [← Array.foldl_toList, size]
    simp
  change joined.terms.foldl f (body.terms.foldl f #[]) (body.terms.foldl f #[]).size =
    joined.terms.foldl f #[]
  rw [extend, full, Array.foldl_append, Array.foldl_eq_foldlM, Array.foldlM_start_stop,
    Array.size_append, Array.extract_append_right, ← Array.foldl_eq_foldlM]
  simp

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

private theorem Test.upper_passes (test : Test)
    (bound : ∀ w, test.left.eval? input values = some w → w.toNat ≤ cap)
    (fit : test.acceptsUpper cap = true) (got : test.eval? input values = some answer) : answer = true := by
  rcases test with ⟨cmp,left,right,takeTrue⟩
  cases takeTrue <;> cases cmp <;> cases right <;> simp [Test.acceptsUpper] at fit
  all_goals
    cases observed : left.eval? input values with
    | none => simp [Test.eval?,observed] at got
    | some w =>
      have h := bound w observed
      simp only [Test.eval?,observed,Option.bind_some] at got
      first
      | have zero : w = 0 := UInt64.toNat_inj.mp (by simp only [UInt64.toNat_zero]; omega)
        simpa [Value.eval?,IR.Cmp.eval,zero,fit.2] using got.symm
      | simpa [Value.eval?,IR.Cmp.eval,
          UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_lt h fit)] using got.symm
      | simpa [Value.eval?,IR.Cmp.eval,
          UInt64.le_iff_toNat_le.mpr (Nat.le_trans h fit)] using got.symm

private theorem Value.eval_push (h : v.eval? input values = some w) (a : UInt64) :
    v.eval? input (values.push a) = some w := by
  cases v with
  | input | literal => exact h
  | term i =>
    obtain ⟨less,rfl⟩ := Array.getElem?_eq_some_iff.mp h
    exact Array.getElem?_push_lt less

private theorem fold_keeps (nodes : List Term) (h : v.eval? input values = some w)
    (computed : nodes.foldlM (fun vs t => (t.eval? input vs).map vs.push) values = some out) :
    v.eval? input out = some w := by
  induction nodes generalizing values with
  | nil => cases computed; exact h
  | cons t ts ih =>
    cases ht : t.eval? input values with
    | none => simp [List.foldlM,ht] at computed
    | some a => exact ih (Value.eval_push h a) (by simpa [List.foldlM,ht] using computed)

/-- Appending later term results preserves both operands and their result. -/
private theorem fold_binary (nodes : List Term)
    (computed : nodes.foldlM (fun vs t => (t.eval? input vs).map vs.push) values = some out)
    (atIndex : nodes[i]? = some (.binary op x y)) :
    ∃ a b, x.eval? input out = some a ∧ y.eval? input out = some b ∧ out[values.size + i]? = some (op.eval a b) := by
  induction nodes generalizing i values with
  | nil => simp at atIndex
  | cons t ts ih =>
    cases ht : t.eval? input values with
    | none => simp [List.foldlM,ht] at computed
    | some w =>
      simp only [List.foldlM,ht,Option.map_some,Option.bind_some] at computed
      cases i with
      | succ i =>
        rw [List.getElem?_cons_succ] at atIndex
        simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ih computed atIndex
      | zero =>
        cases Option.some.inj atIndex
        cases hx : x.eval? input values <;> cases hy : y.eval? input values <;>
          simp [Term.eval?,hx,hy] at ht
        subst w
        refine ⟨_,_,fold_keeps ts (Value.eval_push hx _) computed,fold_keeps ts (Value.eval_push hy _) computed,?_⟩
        exact fold_keeps (v := .term values.size) ts (by simp [Value.eval?]) computed

private theorem Test.addends_spec (test : Test) (body : Body) (h : test.addends? body = some (x,y)) :
    ∃ i lo, body.terms[i]? = some (.binary .add x y) ∧ (lo = x ∨ lo = y) ∧
      (test = ⟨.le,lo,.term i,true⟩ ∨ test = ⟨.lt,.term i,lo,false⟩) := by
  rcases test with ⟨cmp,left,right,taken⟩
  cases cmp <;> cases taken <;> simp [Test.addends?,IR.Cmp.edge] at h
  all_goals
    split at h <;> try contradiction
    rename_i i
    cases t : body.terms[i]? <;> simp [t] at h
    split at h <;> simp [guard] at h
    split at h <;> simp [failure] at h
    rename_i hl
    obtain ⟨rfl,rfl⟩ := h
    first | exact ⟨i,_,t,hl,.inl rfl⟩ | exact ⟨i,_,t,hl,.inr rfl⟩

private theorem Body.factor_read (body : Body) (computed : body.values? input = some values)
    (factor : body.factor? v = some c) (observed : v.eval? input values = some w) :
    Capture.read? c input.word = some w := by
  cases v with
  | literal k => simp [Body.factor?] at factor
  | input slot =>
    simp only [Body.factor?,Option.some.injEq] at factor
    subst c
    change input.word slot = some w at observed
    simp [Capture.read?,Capture.apply,observed]
  | term i =>
    simp only [Body.factor?] at factor
    split at factor <;> try contradiction
    all_goals
      rename_i slot k hit
      cases Option.some.inj factor
      rw [Body.values?,← Array.foldlM_toList] at computed
      obtain ⟨a,b,ha,hb,hv⟩ := fold_binary body.terms.toList computed (by simpa using hit)
      change values[i]? = some w at observed
      simp_all [Capture.read?,Capture.apply,Value.eval?,IR.Bin.eval,UInt64.mul_comm]

private theorem Span.address_add (s : Span) (live : (s.address? input).isSome)
    (base : s.base = some (.word a)) (origin : Capture.read? a input.word = some x)
    (step : Capture.read? ⟨s.cursor,s.scale,s.divisor⟩ input.word = some y) :
    x.toNat + y.toNat < UInt64.size := by
  obtain ⟨_,z,h,word,inside⟩ := s.index_bound live
  simp [base,origin,Inputs.origin?,Origin.resolve] at h
  rw [← h] at inside
  simp [Capture.read?,word] at step
  subst y
  simp only [Span.indexAt,Nat.mul_comm s.scale] at inside
  have div_ : s.divisor < 2^64 := s.divisorFits.2
  have scale : s.scale < 2^64 := s.scaleFits.2
  simp only [Capture.apply,UInt64.toNat_mul,UInt64.toNat_div,UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt div_,Nat.mod_eq_of_lt scale]
  omega

private theorem Body.addressSum_lt (body : Body) (physical : liveSpans input spans)
    (computed : body.values? input = some values) (h : body.addressSum x y spans)
    (hx : x.eval? input values = some a) (hy : y.eval? input values = some b) :
    a.toNat + b.toNat < UInt64.size := by
  cases xk : body.factor? x <;> cases yk : body.factor? y <;>
    simp [Body.addressSum,xk,yk] at h
  have left := body.factor_read computed xk hx
  have right := body.factor_read computed yk hy
  obtain ⟨s,hs,⟨base,step⟩ | ⟨base,step⟩⟩ := h
  · rw [← step] at right
    exact s.address_add (physical s hs) base left right
  · rw [← step] at left
    rw [Nat.add_comm]
    exact s.address_add (physical s hs) base right left

private theorem Test.addends_pass (test : Test) (body : Body)
    (computed : body.values? input = some values) (h : test.addends? body = some (x,y))
    (nowrap : ∀ a b, x.eval? input values = some a → y.eval? input values = some b →
      a.toNat + b.toNat < UInt64.size) (got : test.eval? input values = some answer) : answer = true := by
  obtain ⟨i,lo,node,lower,edge⟩ := test.addends_spec body h
  rw [Body.values?,← Array.foldlM_toList] at computed
  obtain ⟨a,b,hx,hy,hi⟩ := fold_binary body.terms.toList computed (by simpa using node)
  have result : (Value.term i).eval? input values = some (a+b) := by simpa [Value.eval?,IR.Bin.eval] using hi
  have exactAdd : (a+b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add,Nat.mod_eq_of_lt (nowrap _ _ hx hy)]
  have fits : ∃ w, lo.eval? input values = some w ∧ w.toNat ≤ (a+b).toNat := by
    rcases lower with rfl | rfl
    · exact ⟨a,hx,by rw [exactAdd]; omega⟩
    · exact ⟨b,hy,by rw [exactAdd]; omega⟩
  obtain ⟨v,hv,le⟩ := fits
  rcases edge with rfl | rfl
  · simpa [Test.eval?,hv,result,IR.Cmp.eval,UInt64.le_iff_toNat_le.mpr le] using got.symm
  · simpa [Test.eval?,hv,result,IR.Cmp.eval,mt UInt64.lt_iff_toNat_lt.mp (Nat.not_lt_of_le le)] using got.symm

private theorem Test.cellProduct_spec (t : Test) (body : Body)
    (match_ : t.cellProduct? body = some (a,b,k)) :
    ∃ high sum, t = ⟨.eq,.term high,.literal 0,true⟩ ∧
      body.terms[high]? = some (.binary .mulHi (.term sum) (.literal k)) ∧
      body.terms[sum]? = some (.binary .add (.input a) (.input b)) := by
  unfold Test.cellProduct? at match_
  split at match_ <;> try contradiction
  rename_i high
  obtain ⟨node,hhi,match_⟩ := Option.bind_eq_some.mp match_
  split at match_ <;> try contradiction
  rename_i sum scale
  obtain ⟨node,hsum,match_⟩ := Option.bind_eq_some.mp match_
  split at match_ <;> try contradiction
  cases Option.some.inj match_
  exact ⟨_,_,rfl,hhi,hsum⟩

private theorem Span.cell_limit (s : Span) (live : (s.address? input).isSome)
    (origin : s.base = some (.cell a width)) (scale : s.scale = width.toNat) (dense : s.divisor = 1)
    (left : input.word a = some x) (right : input.word s.cursor = some y) :
    (x.toNat + y.toNat) * width.toNat < UInt64.size := by
  obtain ⟨off,cursor,base,at_,fit⟩ := s.index_bound live
  rw [right] at at_
  cases Option.some.inj at_
  simp only [origin,Option.elim_some,Inputs.origin?,Origin.resolve,left,Option.bind_some] at base
  by_cases ok : x.toNat * width.toNat < UInt64.size
  · simp [ok] at base
    subst off
    simp only [Span.indexAt,scale,dense,Nat.div_one,UInt64.toNat_mul,Nat.mod_eq_of_lt ok] at fit
    rw [Nat.add_mul,Nat.mul_comm y.toNat]
    omega
  · simp [ok,guard] at base

private theorem Span.product_bound (s : Span) (live : (s.address? input).isSome)
    (hit : s.matchesProduct (a,b,k)) (hx : input.word a = some x) (hy : input.word b = some y) :
    (x.toNat + y.toNat) * k.toNat < UInt64.size := by
  simp [Span.matchesProduct] at hit
  obtain ⟨⟨scale,dense⟩,⟨capture,step⟩ | ⟨capture,step⟩⟩ := hit
  · exact s.cell_limit live capture scale dense hx (step ▸ hy)
  · rw [Nat.add_comm]
    exact s.cell_limit live capture scale dense hy (step ▸ hx)

private theorem Test.fittedProduct_passes (test : Test) (body : Body)
    (computed : body.values? input = some values) (physical : liveSpans input spans)
    (fit : test.fittedProduct body spans) (got : test.eval? input values = some answer) :
    answer = true := by
  cases keys : test.cellProduct? body with
  | none => simp [Test.fittedProduct,keys] at fit
  | some product =>
    obtain ⟨a,b,k⟩ := product
    obtain ⟨i,j,rfl,hi,plus⟩ := test.cellProduct_spec body keys
    simp [Test.fittedProduct,keys] at fit
    obtain ⟨s,sm,hit⟩ := fit
    rw [Body.values?,← Array.foldlM_toList] at computed
    obtain ⟨x,y,hx,hy,total⟩ := fold_binary body.terms.toList computed (by simpa using plus)
    change input.word a = some x at hx
    change input.word b = some y at hy
    have valid := s.product_bound (physical s sm) hit hx hy
    have bound : (x+y).toNat * k.toNat < UInt64.size := by
      rw [UInt64.toNat_add]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mod_le ..)) valid
    have addr : values[j]? = some (x+y) := by simpa [IR.Bin.eval] using total
    obtain ⟨arg,scale,ha,hb,product⟩ := fold_binary body.terms.toList computed (by simpa using hi)
    change values[j]? = some arg at ha
    rw [addr] at ha
    cases Option.some.inj ha
    cases Option.some.inj hb
    change values[0+i]? = some (UInt64.ofNat ((x+y).toNat * k.toNat / UInt64.size)) at product
    rw [Nat.div_eq_of_lt bound] at product
    have exact_ : values[i]? = some 0 := by simpa using product
    simpa [Test.eval?,Value.eval?,exact_,IR.Cmp.eval] using got.symm

private theorem Test.fittedCells_passes (test : Test) (body : Body)
    (computed : body.values? input = some values) (physical : liveSpans input spans)
    (fit : test.fittedCells body spans) (got : test.eval? input values = some answer) :
    answer = true := by
  rcases Bool.or_eq_true_iff.mp fit with product | addition
  · exact test.fittedProduct_passes body computed physical product got
  split at addition <;> try contradiction
  rename_i a b inputs
  obtain ⟨s,sm,hit⟩ := List.any_eq_true.mp addition
  apply test.addends_pass body computed inputs _ got
  intro x y hx hy
  have valid := s.product_bound (physical s sm) hit hx hy
  simp only [UInt64.toNat_ofNat',Nat.mod_eq_of_lt s.scaleFits.2] at valid
  exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ s.scaleFits.1) valid

private theorem Test.fittedMap_passes (test : Test) (body : Body) (bound : Bounded values bounds)
    (computed : body.values? input = some values) (fit : test.fittedMap body bounds = true)
    (got : test.eval? input values = some answer) : answer = true := by
  rcases Bool.or_eq_true_iff.mp fit with fixed | sum
  · exact test.upper_passes (fun _ h => test.left.bound_of_eval bound h) fixed got
  cases h : test.addends? body with
  | none => simp [h] at sum
  | some pair =>
    obtain ⟨x,y⟩ := pair
    simp [h,Option.any] at sum
    apply test.addends_pass body computed h _ got
    intro a b hx hy
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (x.bound_of_eval bound hx) (y.bound_of_eval bound hy)) sum

/-- Only spans with nonwrapping addresses bound the arithmetic used
    to reach a cell. In particular a reverse transfer supplies no bound. -/
theorem Plan.fitted_test (plan : Plan p) (fit : plan.fittedMap = true) (member : test ∈ plan.body.tests)
    (physical : liveSpans input plan.body.fittedSpans)
    (computed : plan.body.values? input = some values) (got : test.eval? input values = some answer) :
    answer = true := by
  simp only [plan.fitted_eq,Body.fittedMap,Bool.and_eq_true,Bool.or_eq_true] at fit
  rcases fit.2 with ordinary | fitted
  · have fits := (Array.all_eq_true_iff_forall_mem.mp ordinary) test member
    rw [plan.bounds_eq] at fits
    exact test.fittedMap_passes plan.body (plan.body.values_bounded computed) computed fits got
  · have fits := (Array.all_eq_true_iff_forall_mem.mp fitted) test member
    rcases Bool.or_eq_true_iff.mp fits with upper | product
    · exact test.fittedMap_passes plan.body (plan.body.values_bounded computed _ physical) computed upper got
    · exact test.fittedCells_passes plan.body computed physical product got

/-- A partially validated group may omit only tests already known to pass.
    The original predicates and their operands are unchanged. -/
theorem Plan.omitted_test (plan : Plan p) (member : test ∈ plan.body.tests)
    (omitted : test ∉ plan.pendingTests) (physical : liveSpans input plan.body.fittedSpans)
    (computed : plan.body.values? input = some values) (got : test.eval? input values = some answer) :
    answer = true := by
  by_cases fit : plan.fittedMap = true
  · exact plan.fitted_test fit member physical computed got
  rw [Plan.pendingTests,if_neg fit] at omitted
  simp only [Array.mem_filter,member,true_and,
    Bool.not_eq_true',Bool.not_eq_false,Bool.or_eq_true] at omitted
  rcases omitted with ordinary | fitted
  · rw [plan.bounds_eq] at ordinary
    exact test.fittedMap_passes plan.body (plan.body.values_bounded computed) computed ordinary got
  · exact test.fittedMap_passes plan.body (plan.body.values_bounded computed _ physical) computed fitted got

theorem Plan.fittedRow_test (plan : Plan p) (fit : plan.fittedRow = true) (member : test ∈ plan.body.tests)
    (physical : liveSpans input plan.body.fittedSpans)
    (computed : plan.body.values? input = some values) (got : test.eval? input values = some answer) :
    answer = true := by
  by_cases pending : test ∈ plan.pendingTests
  · have covers := (Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true_iff.mp fit).2) test pending
    cases h : test.addends? plan.body with
    | none => simp [h] at covers
    | some pair =>
      obtain ⟨x,y⟩ := pair
      simp [h,Option.any] at covers
      exact test.addends_pass plan.body computed h (fun _ _ hx hy => plan.body.addressSum_lt physical computed covers hx hy) got
  · exact plan.omitted_test member pending physical computed got

open Reference in
private theorem Plan.inputUpper_of (plan : Plan p)
    (typed : ∀ i v, (p.decl.slots[i]?).any (·.ty == .word) → liveAt slots i = .ok v → ∃ w, v = .word w)
    (ok : ∀ i w, readArg slots (.reg i) = .ok w → w.toNat ≤ StoredWord.Frame.upper facts (.reg i)) :
    (⟨slots,mem,plan.cursors,ordinal,images⟩ : Inputs).limits (plan.inputUpper p.decl.slots.toArray facts) := by
  intro i w seen
  unfold Plan.inputUpper
  split
  next valid =>
    obtain ⟨word,stable⟩ := Bool.and_eq_true_iff.mp valid
    have noncursor : plan.cursors.contains i = false := by
      simp only [Plan.stableInput, Bool.and_eq_true, Bool.not_eq_true'] at stable
      exact stable.1.1
    have read : readArg slots (.reg i) = .ok w := by
      cases h : liveAt slots i with
      | error err => simp [Inputs.word,h,Except.toOption] at seen
      | ok v =>
        obtain ⟨x,rfl⟩ := typed i v (by simpa using word) h
        have value : (⟨slots,mem,plan.cursors,ordinal,images⟩ : Inputs).word i = some x := by
          simp only [Inputs.word,h,noncursor]; rfl
        cases Option.some.inj (value.symm.trans seen)
        simp only [readArg,h]; rfl
    exact ok i w read
  next => exact extent_bound w

open Reference in
private theorem Plan.stored_valid (plan : Plan p)
    (trace : Provider.History graph policy grant p start plan.header slots)
    (hit : plan.storedBounds stored = some facts) (i : Nat) (w : UInt64)
    (read : readArg slots (.reg i) = .ok w) : w.toNat ≤ StoredWord.Frame.upper facts (.reg i) := by
  unfold Plan.storedBounds at hit
  obtain ⟨c,rfl,row⟩ := Option.bind_eq_some.mp hit
  cases got : facts.get? i with
  | none => simpa [StoredWord.Frame.upper,got,StoredWord.decode] using extent_bound w
  | some code =>
    apply StoredWord.Plan.upper_on_visit (some c) trace.toRaw _ read
    change c.table[plan.header]?.join.bind _ = _
    rw [row]
    simp [StoredWord.Frame.upper,got]

open Reference in
private theorem Inputs.word_of_active (input : Inputs) (first stop w : UInt64)
    (start : liveAt input.slots i = .ok (.word first))
    (active : input.ordinal < stop.toNat - first.toNat)
    (read : input.word i = some w) : w.toNat < stop.toNat := by
  have lt : first.toNat + input.ordinal < stop.toNat := by omega
  have fits : first.toNat + input.ordinal < UInt64.size := Nat.lt_trans lt stop.toNat_lt
  by_cases inc : i ∈ input.cursors
  · have point : input.word i = some (first.toNat + input.ordinal).toUInt64 := by
      simp [Inputs.word, Except.toOption, start, inc, fits, guard]
    rw [read] at point
    cases Option.some.inj point
    rw [UInt64.toNat_ofNat_of_lt' fits]
    exact lt
  · have point : input.word i = some first := by
      simp [Inputs.word, Except.toOption, start, inc]
    rw [read] at point
    cases Option.some.inj point
    omega

open Reference in
private theorem Plan.header_valid (plan : Plan p)
    (held : InputPlan.Held graph inputs grant)
    (trace : Provider.History graph policy grant p start plan.header slots)
    (hit : plan.headerBounds stored (Thunk.mk fun _ => StoredWord.retainedBounds inputs.writes p) = some facts)
    (read : readArg slots arg = .ok w) : w.toNat ≤ StoredWord.Frame.upper facts arg := by
  cases arg with
  | lit n =>
    cases Except.ok.inj read
    exact Nat.le_refl _
  | reg i =>
    unfold Plan.headerBounds at hit
    split at hit
    · exact plan.stored_valid trace hit i w read
    · exact StoredWord.retained_bound held trace hit read

open Reference in
private theorem Plan.lapUpper_valid (plan : Plan p)
    (held : InputPlan.Held graph inputs grant)
    (trace : Provider.History graph policy grant p start plan.header slots)
    (typed : ∀ i v, (p.decl.slots[i]?).any (·.ty == .word) → liveAt slots i = .ok v → ∃ w, v = .word w)
    (hit : plan.headerBounds stored (Thunk.mk fun _ => StoredWord.retainedBounds inputs.writes p) = some facts)
    (initial : liveAt slots plan.counter = .ok (.word first))
    (limit : readArg slots plan.limit = .ok stop)
    (active : ordinal < stop.toNat - first.toNat) :
    (⟨slots,mem,plan.cursors,ordinal,images⟩ : Inputs).limits (plan.lapUpper p.decl.slots.toArray facts) := by
  intro i w read
  by_cases counter : i = plan.counter
  · subst i
    have next := Inputs.word_of_active _ first stop w initial active read
    have bound := plan.header_valid held trace hit limit
    simp only [Plan.lapUpper, beq_self_eq_true, ↓reduceIte]
    omega
  · have known := plan.inputUpper_of (mem := mem) (ordinal := ordinal) (images := images) typed
        (fun _ _ r => plan.header_valid held trace hit r)
    simpa [Plan.lapUpper, counter] using known i w read

open Reference in
theorem Plan.operands_bounded (plan : Plan p) (stored : StoredWord.Plan p)
    (trace : Provider.History graph policy grant p start plan.header slots)
    (typed : ∀ i v, (p.decl.slots[i]?).any (·.ty == .word) → liveAt slots i = .ok v → ∃ w, v = .word w)
    (got : plan.body.values? ⟨slots,mem,plan.cursors,ordinal,images⟩ = some values) :
    Bounded values (plan.operandBounds p.decl.slots.toArray stored) := by
  unfold Plan.operandBounds
  cases hit : plan.storedBounds stored with
  | none => simpa [plan.bounds_eq] using plan.body.values_bounded got
  | some facts => exact plan.body.values_bounded_with (plan.inputUpper_of typed (plan.stored_valid trace hit)) got

theorem Plan.changed_input (plan : Plan p)
    (changed : i ∈ plan.cursors ∨ (∃ write ∈ plan.writebacks, write.1 = i) ∨
      ∃ r ∈ plan.reductions, r.slot = i) :
    plan.inputUpper slots facts i = StoredWord.wordMax := by
  have unstable : plan.stableInput i = false := by
    rcases changed with h | h | h
    · simp [Plan.stableInput,h]
    · have : plan.writebacks.any (·.1 == i) := by simpa [← Array.any_toList,List.any_eq_true] using h
      simp [Plan.stableInput,this]
    · have : plan.reductions.any (·.slot == i) := by simpa [← Array.any_toList,List.any_eq_true] using h
      simp [Plan.stableInput,this]
  simp [Plan.inputUpper,unstable]

open Reference in
/-- Under the ordinary call-retention contract, every omitted comparison
    still succeeds at any ordinal of the fitted prefix. -/
theorem Plan.fitInputs_omitted (plan : Plan p) (stored : StoredWord.Plan p)
    (held : InputPlan.Held graph inputs grant)
    (trace : Provider.History graph policy grant p start plan.header slots)
    (typed : ∀ i v, (p.decl.slots[i]?).any (·.ty == .word) → liveAt slots i = .ok v → ∃ w, v = .word w)
    (input : Inputs) (frame : input.slots = slots) (cursors : input.cursors = plan.cursors)
    (initial : liveAt slots plan.counter = .ok (.word first))
    (limit : readArg slots plan.limit = .ok stop)
    (active : input.ordinal < stop.toNat - first.toNat)
    (member : test ∈ plan.body.tests) (physical : liveSpans input plan.body.fittedSpans)
    (computed : plan.body.values? input = some values) (got : test.eval? input values = some answer)
    (omitted : test ∉ (plan.fitInputs stored (Thunk.mk fun _ => StoredWord.retainedBounds inputs.writes p)).pendingTests) :
    answer = true := by
  by_cases present : test ∈ plan.pendingTests
  · unfold Plan.fitInputs at omitted
    dsimp only [Id.run,pure,bind,Id.instMonad] at omitted
    split at omitted <;> try contradiction
    split at omitted <;> try contradiction
    split at omitted <;> try contradiction
    rename_i facts hit
    split at omitted <;> try contradiction
    rename_i all
    simp only [Bool.not_eq_true',Bool.not_eq_false] at all
    have fit := Array.all_eq_true_iff_forall_mem.mp all test present
    obtain ⟨_,mem,_,ordinal,images⟩ := input
    dsimp only at frame cursors
    subst_vars
    have known := plan.lapUpper_valid (mem := mem) (images := images) held trace typed hit initial limit active
    have bound := plan.body.values_bounded_with known computed
    exact test.upper_passes (fun _ hx => test.left.boundWith_of_eval bound known hx) fit got
  · exact plan.omitted_test member present physical computed got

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

namespace Vive.Core.Loops.Lanes.Prefix.Predicate

private theorem admitted {body : Body} (ok : body.isPredicate rule slot layout cursors) :
    let limit := fun i => if i = slot then layout.maxValue.toNat else UInt64.size-1
    rule.boundWith (body.upperWith limit) limit ≤ 1 := by
  apply Nat.le_of_not_gt
  intro bad
  simp only [Body.isPredicate, beq_iff_eq, if_pos bad, Id.run, pure, Bool.false_eq_true] at ok

/-- The transition is evaluated in the prepared lane DAG with only its
    incoming carry changed. Failed preparation yields no sample. -/
def update? (plan : Plan p) (rule : Value) (slot : Nat) (inputs : Nat → Inputs)
    (i : Nat) (x : UInt64) : Option UInt64 :=
  let lane := inputs i
  let input := {lane with slots := lane.slots.set! slot (some (.word x))}
  (plan.body.prepare? input).bind (rule.eval? input)

theorem update_bit {plan : Plan q} {inputs : Nat → Inputs} {layout : ByteLayout}
    (accepted : plan.body.isPredicate rule slot layout plan.cursors)
    (held : slot ∉ (inputs i).cursors) (valid : slot < (inputs i).slots.size)
    (small : x ≤ layout.maxValue) (got : update? plan rule slot inputs i x = some y) : Bit y := by
  let input := {inputs i with slots := (inputs i).slots.set! slot (some (.word x))}
  have seed : input.word slot = some x := by
    simp [input,Inputs.word,Reference.liveAt,Except.toOption,Array.set!_eq_setIfInBounds,valid,held]
  let limit := fun i => if i = slot then layout.maxValue.toNat else UInt64.size-1
  have known : input.limits limit := by
    intro j w seen
    by_cases h : j = slot
    · subst j
      simp only [seed,Option.some.injEq] at seen
      simpa [limit, ← seen] using UInt64.le_iff_toNat_le.mp small
    · simpa only [limit,if_neg h] using Nat.le_sub_one_of_lt w.toNat_lt
  obtain ⟨ts, ready, seen⟩ := Option.bind_eq_some.mp got
  have bounds := plan.body.values_bounded_with known (Option.filter_eq_some.mp ready).1
  exact bit_of_bound (Nat.le_trans (rule.boundWith_of_eval bounds known seen) (admitted accepted))

theorem prepared {plan : Plan p} {inputs : Nat → Inputs} {first : Option UInt64} {layout : ByteLayout}
    (accepted : plan.body.isPredicate rule slot layout plan.cursors)
    (home : ∀ i, i < n → slot ∉ (inputs i).cursors ∧ slot < (inputs i).slots.size)
    (entry : first.isSome ∨ seed ≤ 1)
    (cell : ∀ x, first = some x → x ≤ layout.maxValue) (rows : Nat → Transfer)
    (ready : ∀ i, i < n → input? layout first (update? plan rule slot inputs) i = some (rows i))
    (live : j < n) (fits : j < 2^r) :
    let out := (network ⟨0,layout.maxValue⟩ Transfer.follow rows r j).apply (seed &&& layout.maxValue)
    ordered? first (update? plan rule slot inputs) seed (j+1) = some out ∧ (j ≠ 0 ∨ first = none → Bit out) := by
  apply prefixResult layout first _ _ (entry.imp_right fun h => bit_of_bound h) ?_ rows ready live fits
  intro i hi x available y got
  apply update_bit accepted (home i hi).1 (home i hi).2 _ got
  rcases available with (rfl|rfl)|raw
  · exact UInt64.zero_le
  · cases layout <;> decide
  · exact cell x raw

end Vive.Core.Loops.Lanes.Prefix.Predicate
