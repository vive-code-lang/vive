-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Proof

namespace Vive.Core.Loops.Lanes

private theorem insert_members (xs : List Nat) (s : Std.HashSet Nat) :
    i ∈ xs.foldl (·.insert ·) s ↔ i ∈ s ∨ i ∈ xs := by
  induction xs generalizing s with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons,ih,Std.HashSet.mem_insert,List.mem_cons]
    simp only [beq_iff_eq]
    constructor
    · rintro ((eq | old) | tail)
      · exact .inr (.inl eq.symm)
      · exact .inl old
      · exact .inr (.inr tail)
    · rintro (old | eq | tail)
      · exact .inl (.inr old)
      · exact .inl (.inl eq.symm)
      · exact .inr tail

private theorem prepend_covered (step : NonfiniteStep) (later : NonfiniteFrontier) :
    i ∈ (step.prepend later).covered ↔ i = step.result ∨ i ∈ step.parents ∨ i ∈ later.covered := by
  simp only [NonfiniteStep.prepend,insert_members,Std.HashSet.mem_insert,beq_iff_eq]
  constructor
  · rintro ((eq | old) | parent)
    · exact .inl eq.symm
    · exact .inr (.inr old)
    · exact .inr (.inl parent)
  · rintro (eq | parent | old)
    · exact .inl (.inl eq.symm)
    · exact .inr parent
    · exact .inl (.inr old)

private theorem frontier_covers (steps : List NonfiniteStep) {bad : Nat → Prop}
    (propagate : ∀ s ∈ steps, ∀ j ∈ s.parents, bad j → bad s.result)
    (guards : ∀ i ∈ (steps.foldr NonfiniteStep.prepend {}).tests, ¬bad i) :
    ∀ i ∈ (steps.foldr NonfiniteStep.prepend {}).covered, ¬bad i := by
  induction steps with
  | nil => simp
  | cons step rest ih =>
    let later := rest.foldr NonfiniteStep.prepend {}
    have tail := ih (fun s member => propagate s (.tail _ member)) (by
      intro i member
      apply guards i
      change i ∈ (if step.result ∈ later.covered then later.tests else later.tests.insert step.result)
      split
      · exact member
      · exact Std.HashSet.mem_insert.mpr (.inr member))
    have accepted : ¬bad step.result := by
      by_cases seen : step.result ∈ later.covered
      · exact tail _ seen
      · apply guards step.result
        simp [List.foldr,NonfiniteStep.prepend,later] at seen ⊢
        simp [seen]
    intro i member
    rcases (prepend_covered step later).mp member with rfl | parent | other
    · exact accepted
    · exact fun wrong => accepted (propagate step (.head _) i parent wrong)
    · exact tail _ other

private theorem frontier_has_result {steps : List NonfiniteStep} (s : NonfiniteStep) (member : s ∈ steps) :
    s.result ∈ (steps.foldr NonfiniteStep.prepend {}).covered := by
  induction steps with
  | nil => simp at member
  | cons head tail ih =>
    rw [List.foldr_cons,prepend_covered]
    rcases List.mem_cons.mp member with rfl | later
    · exact .inl rfl
    · exact .inr (.inr (ih later))

private abbrev Extends (before after : Array UInt64) :=
  ∀ (i : Nat) (w : UInt64), before[i]? = some w → after[i]? = some w

private theorem extends_push (vs : Array UInt64) (word : UInt64) : Extends vs (vs.push word) := by
  intro i w found
  have lt := (Array.getElem?_eq_some_iff.mp found).1
  simpa [Array.getElem?_push,Nat.ne_of_lt lt] using found

private abbrev runNodes (input : Inputs) (nodes : List Term) (initial : Array UInt64) :=
  nodes.foldlM (fun vs t => (t.eval? input vs).map vs.push) initial

private theorem completed (nodes : List Term) (got : runNodes input nodes before = some after) :
    Extends before after ∧ after.size = before.size + nodes.length := by
  induction nodes generalizing before with
  | nil => cases got; simp [Extends]
  | cons node rest ih =>
    cases value : node.eval? input before with
    | none => simp [runNodes,List.foldlM,value] at got
    | some w =>
      have tail := ih (before := before.push w) (by simpa [runNodes,List.foldlM,value] using got)
      exact ⟨fun i x member => tail.1 i x (extends_push _ _ i x member),by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail.2⟩

private theorem node_evaluated (nodes : List Term) (got : runNodes input nodes before = some after)
    (atNode : nodes[i]? = some term) :
    ∃ prior w, Extends prior after ∧ term.eval? input prior = some w ∧ after[before.size + i]? = some w := by
  induction nodes generalizing before i with
  | nil => simp at atNode
  | cons head rest ih =>
    cases value : head.eval? input before with
    | none => simp [runNodes,List.foldlM,value] at got
    | some w =>
      have tail : runNodes input rest (before.push w) = some after := by simpa [runNodes,List.foldlM,value] using got
      cases i with
      | zero =>
        simp at atNode; subst term
        refine ⟨before,w,(completed _ got).1,value,?_⟩
        exact (completed rest tail).1 before.size w (by simp)
      | succ n =>
        have found := ih tail (by simpa using atNode)
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using found

private theorem kept_after_erasing (terms : List Nat) (set : Std.HashSet Nat)
    (seen : i ∈ set) (absent : i ∉ terms) :
    i ∈ terms.foldl (fun s j => s.erase j) set := by
  induction terms generalizing set with
  | nil => exact seen
  | cons j rest ih =>
    simp only [List.mem_cons,not_or] at absent
    apply ih (set.erase j) _ absent.2
    simpa [Std.HashSet.mem_erase,absent.1,Ne.symm absent.1] using seen

/-- All executed IEEE arithmetic results pass the original nonfinite replay
    checks when the selected frontier passes on the same evaluated lane DAG. -/
theorem Body.nonfiniteChecks_cover (body : Body) (used : Array Bool) (p : IEEE.Precision)
    (got : body.values? input = some values)
    (guards : ∀ (i : Nat), (body.nonfiniteChecks used p)[i]? = some true → ∀ (w : UInt64), values[i]? = some w → ¬WordNonfinite p w)
    (member : s ∈ body.nonfiniteSteps used p) (observed : values[s.result]? = some out) : ¬WordNonfinite p out := by
  let steps := body.nonfiniteSteps used p
  let bad := fun i : Nat => ∃ w, values[i]? = some w ∧ WordNonfinite p w
  have ran : runNodes input body.terms.toList #[] = some values := by
    simpa [runNodes,Body.values?,← Array.foldlM_toList] using got
  have sizes : values.size = body.terms.size := by simpa using (completed _ ran).2
  have checks : ∀ i ∈ (steps.foldr NonfiniteStep.prepend {}).tests, ¬bad i := by
    intro i checked
    rintro ⟨w,atI,nonfinite⟩
    have present : i < body.terms.size := sizes ▸ (Array.getElem?_eq_some_iff.mp atI).1
    by_cases cast : i ∈ body.truncationInputs used p
    · obtain ⟨⟨t,j⟩,inside,src⟩ := List.mem_filterMap.mp cast
      change (if used[j]! then t.truncationInput? p else none) = some i at src
      split at src <;> try contradiction
      obtain ⟨prior,result,prefixOk,eval,_⟩ := node_evaluated _ ran (List.mk_mem_zipIdx_iff_getElem?.mp inside)
      obtain ⟨v,found,finite⟩ := t.truncationInput_finite src eval
      have same := prefixOk _ _ found
      rw [atI] at same
      cases same
      exact finite nonfinite
    apply guards i _ w atI nonfinite
    rw [Array.getElem?_eq_getElem (by simpa [Body.nonfiniteChecks] using present)]
    simpa [Body.nonfiniteChecks,steps] using (Std.HashSet.mem_iff_contains.mp (kept_after_erasing _ _ checked cast))
  intro violation
  apply (frontier_covers steps ?_ checks s.result (frontier_has_result s member)) ⟨out,observed,violation⟩
  intro step reached j parent
  rintro ⟨x,atJ,nonfinite⟩
  obtain ⟨⟨term,i⟩,inside,projected⟩ := List.mem_filterMap.mp reached
  change (if used[i]! then term.nonfiniteStep? i p else none) = some step at projected
  split at projected <;> try contradiction
  have atNode : body.terms.toList[i]? = some term := List.mk_mem_zipIdx_iff_getElem?.mp inside
  obtain ⟨prior,w,prefixOk,eval,atI⟩ := node_evaluated _ ran atNode
  cases term <;> simp [Term.nonfiniteStep?] at projected
  rename_i op
  cases parents : nonfiniteInputs? p op with
  | none => simp [parents] at projected
  | some inputs =>
    simp [parents] at projected
    subst step
    obtain ⟨v,mem,ref⟩ := List.mem_filterMap.mp parent
    cases v <;> simp at ref
    subst j
    refine ⟨w,by simpa using atI,Term.nonfinite_of_input op parents mem ?_ eval⟩
    intro source found
    have same := prefixOk _ _ found
    rw [atJ] at same
    cases same
    exact nonfinite

/-- Every operand path from this node consists of status-preserving terms. -/
inductive StatusFree (body : Body) : Nat → Prop where
  | node (atNode : body.terms[i]? = some term) (ok : term.changesFPStatus = false)
      (parents : ∀ j, .term j ∈ term.operands → StatusFree body j) : StatusFree body i

private theorem binary_shape (t : Term) (h : t.binaryAt p = true) :
    ∃ op a b, t = .scalar (.binary p op a b) := by
  unfold Term.binaryAt at h
  split at h
  · simp only [beq_iff_eq] at h
    subst p
    exact ⟨_,_,_,rfl⟩
  · contradiction

theorem quietMask_eq (p : IEEE.Precision) : quietMask p = (IEEE.quietNaN p).toNat.toUInt64 := by
  cases p <;> decide

theorem quiet_band (word m : UInt64)
    (quiet : quietMask p &&& word = quietMask p) (keeps : quietMask p &&& m = quietMask p) :
    quietMask p &&& (word &&& m) = quietMask p := by
  rw [← UInt64.and_assoc, quiet, keeps]

private theorem nan_above_infinity (p : IEEE.Precision) (bits : IEEE.Raw p)
    (higher : (IEEE.infinity p false).toNat < bits.toNat % 2 ^ (p.width - 1)) :
    (IEEE.decode p bits).isNaN := by
  have inf : (IEEE.infinity p false).toNat = p.special * p.unit := by cases p <;> decide
  rw [inf] at higher
  have parts : bits.toNat / p.unit % 2^p.exponentBits = p.special ∧ bits.toNat % p.unit ≠ 0 := by
    cases p <;> simp [IEEE.Precision.width,IEEE.Precision.exponentBits,IEEE.Precision.fractionBits,
      IEEE.Precision.special,IEEE.Precision.unit] at higher ⊢ <;> omega
  simp [IEEE.decode,parts.1,parts.2,IEEE.Number.isNaN]

/-- Every encoding except NaN survives the selection unchanged, including
    signed zero and infinity. The replacement is itself a representable NaN. -/
theorem changesOnlyNaNs_sound (bits : IEEE.Raw p) (h : changesOnlyNaNs p mask limit replacement) :
    replacement < 2 ^ p.width ∧
      (limit < bits.toNat &&& mask →
        (IEEE.decode p bits).isNaN ∧ (IEEE.decode p (BitVec.ofNat p.width replacement)).isNaN) := by
  obtain ⟨low,threshold,fits,nan⟩ := of_decide_eq_true h
  refine ⟨fits,fun test => ⟨nan_above_infinity p bits ?_,nan_above_infinity p _ ?_⟩⟩
  · have small : bits.toNat &&& mask < 2 ^ (p.width - 1) := Nat.lt_of_le_of_lt Nat.and_le_right low
    rw [← Nat.mod_eq_of_lt small,Nat.and_mod_two_pow] at test
    exact Nat.lt_of_le_of_lt threshold (Nat.lt_of_lt_of_le test (Nat.and_le_left ..))
  · simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] using nan

/-- Clearing bits below a lower threshold leaves a higher comparison
    on the same masked field unchanged. -/
theorem lower_mask_preserves_upper (raw keep mask low high : UInt64) (order : low ≤ high) :
    high < ((if raw &&& mask < low then raw &&& keep else raw) &&& mask) ↔ high < raw &&& mask := by
  by_cases small : raw &&& mask < low
  · have bound : (raw &&& keep) &&& mask ≤ raw &&& mask := by
      rw [UInt64.and_comm raw keep, UInt64.and_assoc]
      exact UInt64.and_le_right
    have old : raw &&& mask ≤ high := Nat.le_trans (Nat.le_of_lt small) order
    have current : (raw &&& keep) &&& mask ≤ high := Nat.le_trans bound old
    simp only [if_pos small]
    exact iff_of_false (Nat.not_lt.mpr current) (Nat.not_lt.mpr old)
  · simp [small]

/-- The exponent and quiet bit give a lower bound on a masked quiet NaN. -/
theorem quiet_mask_lower (word m : UInt64) (quiet : quietMask p &&& word = quietMask p) :
    quietMask p &&& m ≤ word &&& m := by
  rw [← quiet, UInt64.and_assoc]
  exact UInt64.and_le_right

/-- A threshold below the masked quiet bits forwards the old word. -/
theorem quiet_mask_identity (word m t : UInt64)
    (quiet : quietMask p &&& word = quietMask p) (keeps : t ≤ quietMask p &&& m)
    (source : terms[j]? = some word)
    (left : terms[x]? = (Term.binary .band (.term j) (.literal m)).eval? input terms) :
    (Term.select ⟨.lt,.term x,.literal t,true⟩ yes (.term j)).eval? input terms = some word := by
  have lower := quiet_mask_lower word m quiet
  have test : ¬word &&& m < t := Nat.not_lt.mpr (Nat.le_trans keeps lower)
  simp [Term.eval?, Value.eval?, Test.eval?, IR.Cmp.eval, IR.Bin.eval, left, source, test]

/-- A strict comparison with a threshold below the masked quiet bits
    selects the same replacement for every sign and payload. -/
theorem quiet_mask_replace (word m t replacement : UInt64)
    (quiet : quietMask p &&& word = quietMask p) (overwrites : t < quietMask p &&& m)
    (source : terms[j]? = some word)
    (right : terms[x]? = (Term.binary .band (.term j) (.literal m)).eval? input terms) :
    (Term.select ⟨.lt,.literal t,.term x,true⟩ (.literal replacement) other).eval? input terms =
      some replacement := by
  have test : t < word &&& m := Nat.lt_of_lt_of_le overwrites (quiet_mask_lower word m quiet)
  simp [Term.eval?, Value.eval?, Test.eval?, IR.Cmp.eval, IR.Bin.eval, right, source, test]

def PayloadOrigins.covers : PayloadOrigins → Nat → Prop
  | .clean, _ => False
  | .one i, n => i = n
  | .many, _ => True

theorem PayloadOrigins.join_covers (a b : PayloadOrigins) (n : Nat)
    (seen : a.covers n ∨ b.covers n) : (a.join b).covers n := by
  cases a <;> cases b <;> simp [join, covers] at *
  all_goals try assumption
  case one.one i j => by_cases same : i = j <;> simp_all [same, covers]

theorem PayloadOrigins.overwrite_covers (a b : PayloadOrigins) (n : Nat)
    (seen : a.covers n) (other : b ≠ .one n) : (a.overwrite b).covers n := by
  cases a <;> cases b <;> simp [overwrite, covers] at *
  all_goals try assumption
  case one.one i j => by_cases same : i = j <;> simp_all [same, covers]

/-- The packed renderer's eligibility test covers all status-changing terms,
    including those with no observable result. -/
theorem Body.directBinary_sound (body : Body) {i : Nat} {term : Term}
    (accepted : body.directBinary = true)
    (atNode : body.terms[i]? = some term) (effect : term.changesFPStatus = true) :
    (∃ op a b, term = .scalar (.binary body.binaryPrecision op a b)) ∧
    (∀ j, .term j ∈ term.operands → StatusFree body j ∨
      (j < i ∧ BinaryInput body body.binaryPrecision j)) := by
  suffices sound : ∀ free, Body.directBinary.go body body.binaryPrecision free = true → free.size ≤ i →
      (∀ j, free[j]? = some true → StatusFree body j) → _ by
    exact sound #[] accepted (by simp) (by simp)
  intro free
  induction free using Body.directBinary.go.induct body body.binaryPrecision with
  | case2 free done =>
    have := (Array.getElem?_eq_some_iff.mp atNode).1
    omega
  | case1 free h t inputs ih =>
    intro ok next before
    rw [Body.directBinary.go, dif_pos h] at ok
    change ((!t.changesFPStatus || (t.binaryAt body.binaryPrecision && inputs)) &&
      Body.directBinary.go body body.binaryPrecision (free.push (!t.changesFPStatus && inputs))) = true at ok
    rw [Bool.and_eq_true] at ok
    have parents (clean : inputs = true) (j) (mem : .term j ∈ t.operands) :
        StatusFree body j ∨ (t.binaryAt body.binaryPrecision = true ∧ j < free.size ∧
          BinaryInput body body.binaryPrecision j) := by
      have hit := List.all_eq_true.mp clean (Value.term j) mem
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hit
      rcases hit with known | ⟨⟨binary,earlier⟩,op⟩
      · exact .inl (before j known)
      exact .inr ⟨binary,earlier,((body.binaryInput? body.binaryPrecision j).get op).down⟩
    have here : body.terms[free.size]? = some t := Array.getElem?_eq_getElem h
    by_cases eq : i = free.size
    · rw [eq, here, Option.some.injEq] at atNode
      subst term
      simp [effect] at ok
      refine ⟨binary_shape t ok.1.1, fun j mem => ?_⟩
      rcases parents ok.1.2 j mem with free | ⟨_,earlier,op⟩
      · exact .inl free
      · exact .inr ⟨by omega,op⟩
    apply ih ok.2 (by simp only [Array.size_push]; omega)
    intro j kept
    rw [Array.getElem?_push] at kept
    split at kept
    · subst j
      simp at kept
      refine .node here kept.1 (fun k mem => ?_)
      rcases parents kept.2 k mem with free | ⟨binary,_⟩
      · exact free
      · obtain ⟨op,x,y,shape⟩ := binary_shape t binary
        simp [shape,Term.changesFPStatus,ScalarOp.arithmetic,ScalarOp.arithmeticPrecision?] at kept
    · exact before j kept

end Vive.Core.Loops.Lanes
