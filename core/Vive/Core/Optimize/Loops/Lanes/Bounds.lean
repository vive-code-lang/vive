-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Body
import Vive.Core.Optimize.Loops.Lanes.TermBounds
import Vive.Core.Optimize.Loops.Lanes.PrefixProof
import Vive.Core.StoredWord.Retained

namespace Vive.Core.Loops.Lanes

/-- Count complete strides and a final field when its trailing padding is
    absent. Adjacent fields have no such remainder. -/
theorem field_capacity (length stride width i : Nat) (positive : 0 < width) (apart : width ≤ stride) :
    let cap := length / stride + (if width ≤ length % stride then 1 else 0)
    cap ≤ length ∧ (i < cap ↔ i * stride + width ≤ length) := by
  dsimp
  have base := Nat.mul_le_mul_left (length / stride) (show 1 ≤ stride by omega)
  have split := Nat.mod_add_div length stride
  rw [Nat.mul_comm] at split
  have rest := Nat.mod_lt length (show 0 < stride by omega)
  rcases Nat.lt_trichotomy i (length / stride) with before | at_ | after
  · have h := Nat.mul_le_mul_right stride (show i+1 ≤ length / stride by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    split <;> omega
  · subst i
    split <;> omega
  · have h := Nat.mul_le_mul_right stride (show length / stride + 1 ≤ i by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    split <;> omega

/-- The whole clipped prefix ended before the authored stop. If the
    checked scale passes, the first read refuses without any edit. -/
theorem clipped_refuses {i first stop stride : Nat} (layout : ByteLayout)
    (live : Reference.readByteView slots src = .ok view) (apart : layout.bytes ≤ stride)
    (capacity : cap = view.length / stride + (if layout.bytes ≤ view.length % stride then 1 else 0))
    (advanced : i = first + (min stop cap - first)) (remaining : i < stop)
    (fits : i ≤ StoredWord.wordMax / stride)
    (offset : Reference.readArg slots arg = .ok (i * stride).toUInt64) :
    Reference.runOp policy slots mem (.byteLoad dst src arg layout) = .ok ⟨false,slots,mem⟩ := by
  have width : 0 < layout.bytes := by cases layout <;> decide
  have scaled := (Nat.le_div_iff_mul_le (show 0 < stride by omega)).mp fits
  have size : i * stride < UInt64.size := by unfold StoredWord.wordMax UInt64.size at *; omega
  have short := (field_capacity view.length stride layout.bytes i width apart).2
  have past : view.length < (i * stride).toUInt64.toNat + layout.bytes := by
    rw [UInt64.toNat_ofNat_of_lt' size]
    omega
  simp only [Reference.runOp,live,offset,bind,Except.bind,pure,Except.pure,past,↓reduceIte]

variable {input : Inputs} {w : UInt64} {v : Value}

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
  rw [Body.values?,← Array.foldlM_toList] at computed
  have scaled {s : Span} {i a b : Nat} {k : UInt64} (sm : s ∈ spans)
      (hit : s.matchesProduct (a,b,k))
      (plus : body.terms[i]? = some (.binary .add (.input a) (.input b))) :
      ∃ w, values[i]? = some w ∧ w.toNat * k.toNat < UInt64.size := by
    obtain ⟨x,y,hx,hy,total⟩ := fold_binary body.terms.toList computed (by simpa using plus)
    refine ⟨x+y,by simpa [IR.Bin.eval] using total,?_⟩
    rw [UInt64.toNat_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mod_le ..))
      (s.product_bound (physical s sm) hit hx hy)
  cases keys : test.cellProduct? body with
  | none =>
    simp only [Test.fittedProduct,keys] at fit
    split at fit <;> try contradiction
    rename_i i left
    split at fit <;> try contradiction
    rename_i a b plus
    obtain ⟨s,sm,ok⟩ := List.any_eq_true.mp fit
    obtain ⟨hit,upper⟩ := Bool.and_eq_true_iff.mp ok
    apply test.upper_passes _ upper got
    intro w seen
    obtain ⟨index,addr,valid⟩ := scaled sm hit plus
    simp only [left,Value.eval?,addr,Option.some.injEq] at seen
    subst w
    simp only [UInt64.toNat_ofNat',Nat.mod_eq_of_lt s.scaleFits.2] at valid
    apply (Nat.le_div_iff_mul_le s.scaleFits.1).mpr
    unfold StoredWord.wordMax UInt64.size at *
    omega
  | some product =>
    obtain ⟨a,b,k⟩ := product
    obtain ⟨i,j,rfl,hi,plus⟩ := test.cellProduct_spec body keys
    simp [Test.fittedProduct,keys] at fit
    obtain ⟨s,sm,hit⟩ := fit
    obtain ⟨index,addr,bound⟩ := scaled sm hit plus
    obtain ⟨arg,scale,ha,hb,product⟩ := fold_binary body.terms.toList computed (by simpa using hi)
    change values[j]? = some arg at ha
    rw [addr] at ha
    cases Option.some.inj ha
    cases Option.some.inj hb
    change values[0+i]? = some (UInt64.ofNat (index.toNat * k.toNat / UInt64.size)) at product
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
    (computed : body.values? input = some values) (fit : test.fittedMap body ⟨spans,bounds⟩ = true)
    (got : test.eval? input values = some answer) (live : liveSpans input spans := by simp [liveSpans]) :
    answer = true := by
  rcases Bool.or_eq_true_iff.mp fit with fixed | sum
  · exact test.upper_passes (fun _ h => test.left.capIn_of_eval live bound h) fixed got
  cases h : test.addends? body with
  | none => simp [h] at sum
  | some pair =>
    obtain ⟨x,y⟩ := pair
    simp [h,Option.any] at sum
    apply test.addends_pass body computed h _ got
    intro a b hx hy
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (x.capIn_of_eval live bound hx) (y.capIn_of_eval live bound hy)) sum

/-- Only spans with nonwrapping addresses bound the arithmetic used
    to reach a cell. In particular a reverse transfer supplies no bound. -/
theorem Plan.fitted_test (plan : Plan p) (fit : plan.fittedMap = true) (member : test ∈ plan.body.tests)
    (physical : liveSpans input plan.body.fittedSpans)
    (computed : plan.body.values? input = some values) (got : test.eval? input values = some answer) :
    answer = true := by
  simp only [plan.fitted_eq,Body.fittedMap,Body.mapChecks] at fit
  split at fit <;> try contradiction
  rename_i accepted
  simp only [Bool.and_eq_true,Bool.or_eq_true] at accepted
  rcases accepted.2 with ordinary | fitted
  · have fits := (Array.all_eq_true_iff_forall_mem.mp ordinary) test member
    rw [plan.bounds_eq] at fits
    exact test.fittedMap_passes plan.body (plan.body.values_bounded computed) computed fits got
  · have fits := (Array.all_eq_true_iff_forall_mem.mp fitted) test member
    rcases Bool.or_eq_true_iff.mp fits with upper | product
    · exact test.fittedMap_passes plan.body (plan.body.values_bounded computed _ physical) computed upper got physical
    · exact test.fittedCells_passes plan.body computed physical product got

private theorem Plan.pending_of_unfit (plan : Plan p) (unfit : ¬plan.fittedMap) :
    plan.pendingTests = plan.body.tests.filter (fun t =>
      !(t.fittedMap plan.body ⟨[],plan.wordBounds.get⟩ ||
        t.fittedMap plan.body plan.body.clippedBounds.get)) := by
  simp only [Plan.fittedMap,Plan.pendingTests,plan.checks_eq,Body.mapChecks] at unfit ⊢
  split
  · simp_all only [MapChecks.isFitted,if_pos,not_true_eq_false]
  · rfl

/-- A partially validated group may omit only tests already known to pass.
    The original predicates and their operands are unchanged. -/
theorem Plan.omitted_test (plan : Plan p) (member : test ∈ plan.body.tests)
    (omitted : test ∉ plan.pendingTests) (physical : liveSpans input plan.body.fittedSpans)
    (computed : plan.body.values? input = some values) (got : test.eval? input values = some answer) :
    answer = true := by
  by_cases fit : plan.fittedMap = true
  · exact plan.fitted_test fit member physical computed got
  rw [plan.pending_of_unfit fit] at omitted
  simp only [Array.mem_filter,member,true_and,
    Bool.not_eq_true',Bool.not_eq_false,Bool.or_eq_true] at omitted
  rcases omitted with ordinary | fitted
  · rw [plan.bounds_eq] at ordinary
    exact test.fittedMap_passes plan.body (plan.body.values_bounded computed) computed ordinary got
  · exact test.fittedMap_passes plan.body (plan.body.values_bounded computed _ physical) computed fitted got physical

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
  next => exact StoredWord.word_le_max w

open Reference in
private theorem Plan.stored_valid (plan : Plan p)
    (trace : Provider.History graph policy grant p start plan.header slots)
    (hit : plan.storedBounds stored = some facts) (i : Nat) (w : UInt64)
    (read : readArg slots (.reg i) = .ok w) : w.toNat ≤ StoredWord.Frame.upper facts (.reg i) := by
  unfold Plan.storedBounds at hit
  obtain ⟨c,rfl,row⟩ := Option.bind_eq_some.mp hit
  cases got : facts.get? i with
  | none => simpa [StoredWord.Frame.upper,got,StoredWord.decode] using StoredWord.word_le_max w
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
theorem Plan.grouped_test (plan : Plan p) {first stop : UInt64} (member : test ∈ plan.body.tests)
    (omitted : test ∉ plan.groupTests) (physical : liveSpans input plan.body.fittedSpans)
    (computed : plan.body.values? input = some values) (got : test.eval? input values = some answer)
    (initial : liveAt input.slots plan.counter = .ok (.word first))
    (active : input.ordinal < stop.toNat - first.toNat) : answer = true := by
  by_cases present : test ∈ plan.pendingTests
  · have safe (w : UInt64) (read : input.word plan.counter = some w) : w.toNat + 1 < UInt64.size :=
      Nat.lt_of_le_of_lt (input.word_of_active first stop w initial active read) stop.toNat_lt
    by_cases upper : test.left = .input plan.counter ∧ test.acceptsUpper (UInt64.size-2)
    · refine test.upper_passes ?_ upper.2 got
      intro w h
      rw [upper.1] at h
      have := safe w h
      omega
    simp only [groupTests,Array.mem_filter,present,true_and] at omitted
    split at omitted <;> simp_all
    all_goals
      rename_i _ _ sum
      apply test.addends_pass plan.body computed sum _ got
      intro a b ha hb
      simp only [Value.eval?,Option.some.injEq] at ha hb
      subst_vars
      first | exact safe _ ha | simpa [Nat.add_comm] using safe _ hb
  · exact plan.omitted_test member present physical computed got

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

open Reference in
/-- A non-cursor word keeps its certified header bound at every lane.
    Either operand may use this bound in `WordNarrow.shift_eq`. -/
theorem Plan.invariantCap_sound (plan : Plan p) (stored : StoredWord.Plan p)
    (reach : Reachable prog policy root args initial p plan.header slots)
    (live : liveAt slots i = .ok (.word x)) (fixed : plan.cursors.contains i = false)
    (mem : Memory) (n : Nat) :
    (⟨slots,mem,plan.cursors,n,images⟩ : Inputs).word i = some x ∧
      x.toNat ≤ plan.operandCap stored (.input i) := by
  constructor
  · simp only [Inputs.word,live,fixed]; rfl
  · simp only [Plan.operandCap,fixed,Bool.false_eq_true,↓reduceIte]
    cases hit : stored.upper? plan.header (.reg i) with
    | none => exact StoredWord.word_le_max x
    | some cap => exact stored.upper_bound reach hit (by simp only [readArg,live]; rfl)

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
theorem Plan.fitInputs_omitted (plan : Plan p) (table : SlotTable p) (stored : StoredWord.Plan p)
    (held : InputPlan.Held graph inputs grant)
    (trace : Provider.History graph policy grant p start plan.header slots)
    (typed : ∀ i v, (p.decl.slots[i]?).any (·.ty == .word) → liveAt slots i = .ok v → ∃ w, v = .word w)
    (input : Inputs) (frame : input.slots = slots) (cursors : input.cursors = plan.cursors)
    (initial : liveAt slots plan.counter = .ok (.word first))
    (limit : readArg slots plan.limit = .ok stop)
    (active : input.ordinal < stop.toNat - first.toNat)
    (member : test ∈ plan.body.tests) (physical : liveSpans input plan.body.fittedSpans)
    (computed : plan.body.values? input = some values) (got : test.eval? input values = some answer)
    (omitted : test ∉ (plan.fitInputs table stored (Thunk.mk fun _ => StoredWord.retainedBounds inputs.writes p)).groupTests) :
    answer = true := by
  by_cases present : test ∈ plan.groupTests
  · unfold Plan.fitInputs at omitted
    dsimp only [Id.run,pure,bind,Id.instMonad] at omitted
    rw [table.property] at omitted
    split at omitted <;> try contradiction
    split at omitted <;> try contradiction
    split at omitted <;> try contradiction
    rename_i facts hit
    split at omitted <;> try contradiction
    rename_i all
    simp only [Bool.not_eq_true',Bool.not_eq_false] at all
    have fit := Array.all_eq_true_iff_forall_mem.mp all test (Array.mem_filter.mp present).1
    obtain ⟨_,mem,_,ordinal,images⟩ := input
    dsimp only at frame cursors
    subst_vars
    have known := plan.lapUpper_valid (mem := mem) (images := images) held trace typed hit initial limit active
    have bound := plan.body.values_bounded_with known computed
    exact test.upper_passes (fun _ hx => test.left.boundWith_of_eval bound known hx) fit got
  · exact plan.grouped_test member present physical computed got (by rw [frame]; exact initial) active

/-- A flag pack processes the complete prefix. The count guard implies
    a zero initial position and keeps every shift within a word. -/
theorem Plan.maskReduction_prefix (q : Plan p) {bits : Nat} {fold : FlagFold}
    {limit : UInt64} {start : Nat} (chosen : q.maskReduction? = some (bits,fold))
    (bound : q.limit = .lit limit) (covers : bits ≤ limit.toNat - start) :
    limit.toNat = bits ∧ start = 0 ∧ 0 < bits ∧ bits ≤ 64 := by
  unfold Plan.maskReduction? at chosen
  simp only [guard, bind, Option.bind] at chosen
  repeat' first | split at chosen | contradiction
  all_goals simp_all [pure] <;> omega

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
