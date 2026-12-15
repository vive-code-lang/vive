-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow
import Vive.Core.StoredWordPlan
import Vive.Core.StoredWord.Transfer.Proof
import Vive.Core.CallFrame.Outcomes
import Vive.Core.ReferenceHistory
import Vive.Core.ReferenceFacts

/-! Word bounds established by a closed flow table hold on every visit. -/
namespace Vive.Core.StoredWord
open Reference

private theorem reaches {proc : CheckedProc}
    (fetch : proc.code[pc]? = some (.step op yes no)) (legal : ok = true ∨ CallFrame.canRefuse op) :
    (if ok then yes else no,transfer facts op ok) ∈ edges proc pc facts :=
  CallFrame.outcome fetch legal

theorem edge_sound (valid : Valid facts s) (step : Reference.RawStep proc policy pc s dst t) :
    ∃ out, (dst,out) ∈ edges proc pc facts ∧ Valid out t := by
  cases step with
  | jump atPC => exact ⟨facts,by simp [edges,CallFrame.outcomes,atPC],valid⟩
  | @op m instr out yes no atPC raw =>
    exact ⟨_,reaches atPC (CallFrame.ordinary raw),valid.primitive raw⟩
  | @scheduled instr yes no ok _ atPC event =>
    refine ⟨_,reaches atPC (CallFrame.scheduled event),
      valid.step ?_ ?_⟩
    · cases event <;> intro _ _ hit <;> contradiction
    · cases event <;> intro _ hit <;> contradiction
  | @denied instr yes _ atPC why =>
    refine ⟨_,reaches (ok := false) atPC (.inr (CallFrame.denied why)),
      valid.step ?_ (fun _ _ _ => rfl)⟩
    cases why <;> intro _ _ hit <;> contradiction
  | @windowRefused _ name types args w ws yes atPC =>
    exact ⟨_,reaches (ok := false) atPC (.inr rfl),
      valid.kept (written := args) (fun _ _ => rfl)⟩
  | @call yes no args name types windows atPC ok returned =>
    exact ⟨_,reaches (ok := ok) atPC (.inr rfl),
      valid.kept (Range.call_other _ returned args)⟩

private theorem join_valid (right : Valid r s) : Valid (Frame.join l r) s := by
  intro i w found
  by_cases all : w = 0
  · subst w; exact word_le_max _
  obtain ⟨a,b,_,hr,rfl⟩ := Frame.get_join l r i w found all
  cases a <;> cases b <;> simp [Frame.joinValue,decode] at *
  all_goals first | exact word_le_max _ | exact Nat.le_trans (right _ _ hr) (Nat.le_max_right ..)

/-- Any machine whose steps respect the transfer keeps the table valid.
    The initial frame bounds admit arbitrary inputs. -/
theorem Certificate.valid_visit (c : Certificate proc flow)
    (trace : Analysis.Visit step start pc s)
    (sound : ∀ {pc facts s dst t}, Valid facts s → step pc s dst t →
      ∃ out, (dst,out) ∈ flow pc facts ∧ Valid out t) :
    ∃ facts, c.table[pc]?.join = some facts ∧ Valid facts s :=
  Analysis.closed_facts_on_visit c.closed (Valid.unknown start _)
    (fun h ok => beq_iff_eq.mp h ▸ join_valid ok) sound trace

private theorem register_bound (plan : Plan proc) (trace : Analysis.Visit (RawStep proc policy) start pc s)
    (hit : plan.bound? pc j = some cap) (value : readArg s (.reg j) = .ok w) : w.toNat ≤ cap := by
  cases plan with
  | none => contradiction
  | some c =>
    obtain ⟨facts,found,correct⟩ := c.valid_visit trace edge_sound
    change ((c.table[pc]?).join.bind fun fs => (fs.get? j).map decode) = some cap at hit
    rw [found] at hit
    cases atSlot : facts.get? j with
    | none => simp [atSlot] at hit
    | some code =>
      simp [atSlot] at hit
      simpa [← hit,Range.seen value] using correct j code atSlot

/-- A reachable word has the compiler's upper bound after any loop backedge,
    refused window or ordinary call return. -/
theorem Plan.upper_on_visit (plan : Plan proc) (trace : Analysis.Visit (RawStep proc policy) start pc s)
    (hit : plan.upper? pc a = some cap) (value : readArg s a = .ok w) : w.toNat ≤ cap := by
  cases a with
  | lit k =>
    change Except.ok k = Except.ok w at value
    cases value
    exact Nat.le_of_eq (Option.some.inj hit)
  | reg j => exact register_bound plan trace hit value

theorem Plan.upper_bound (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.upper? pc a = some cap) (value : readArg s a = .ok w) : w.toNat ≤ cap := by
  obtain ⟨_,trace⟩ := reach.history
  exact plan.upper_on_visit trace.toRaw hit value

namespace Addition
open Vive.Analysis (Visit)
variable {q : CheckedProc} {policy : RunPolicy} {pc pred dst : Nat} {s t : Slots} {plan : Plan q}
variable {x y : Arg} {a b : UInt64}

private theorem unique (xs : List (Nat × Nat)) (src : Array Nat) (hk : k ≤ n)
    (found : (xs.foldl (markInput n) src)[dst]? = some k) :
    (src[dst]? = some k ∨ src[dst]? = some n) ∧ ∀ i < n, (dst,i) ∈ xs → i = k := by
  induction xs generalizing src with
  | nil => simp_all
  | cons h t ih =>
    obtain ⟨first,rest⟩ := ih (markInput n src h) found
    simp only [markInput,Array.getElem?_modify] at first
    constructor
    · cases prev : src[dst]? <;> simp [prev] at first
      split at first <;> simp at first
      · split at first <;> simp_all <;> omega
      · simpa using first
    · intro i live hit
      rcases List.mem_cons.mp hit with rfl | tail
      · cases prev : src[dst]? <;> simp [prev] at first
        split at first <;> omega
      · exact rest i live tail

private theorem sole (step : RawStep q policy i s dst t) (found : (sources q.code)[dst]? = some k)
    (hk : k < q.code.size) : i = k := by
  let edgesOf := fun (pc : Nat) => CallFrame.outcomes q.code[pc]? pc (fun _ _ => pc)
  let xs := (List.range q.code.size).flatMap edgesOf
  have row : (xs.foldl (markInput q.code.size) (Array.replicate q.code.size q.code.size))[dst]? = some k := by
    simpa only [xs,List.flatMap,List.foldl_flatten,List.foldl_map,sources,Analysis.Indexed.foldlRange_list] using found
  obtain ⟨f,edge,_⟩ := edge_sound (Valid.unknown s 0) step
  unfold edges at edge
  have src : i < q.code.size := by
    by_cases h : i < q.code.size
    · exact h
    simp [Array.getElem?_eq_none (by omega : q.code.size ≤ i),CallFrame.outcomes] at edge
  refine (unique xs _ (Nat.le_of_lt hk) row).2 i src (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr src,?_⟩)
  simp only [edgesOf,CallFrame.outcomes] at edge ⊢
  split at edge <;> simp_all
  rcases edge with yes | no
  · exact .inl yes.1
  · exact .inr ⟨no.1,no.2.1⟩

private theorem unpack (has : addend fits pred left right ins) :
    ∃ dst x y yes no, ins = .step (.bin .add dst x y) yes no ∧
      right = .reg dst ∧ (left = x ∨ left = y) ∧ fits pred x y := by
  unfold addend at has
  split at has <;> try contradiction
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at has
  exact ⟨_,_,_,_,_,rfl,has.1.1,has.1.2,has.2⟩

theorem noWrap (visit : Visit (RawStep q policy) start pred s) (cap : intervals plan pred x y)
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) : (a+b).toNat = a.toNat+b.toNat := by
  rw [UInt64.toNat_add]
  apply Nat.mod_eq_of_lt
  unfold intervals at cap
  split at cap <;> try contradiction
  rename_i cap1 cap2 h1 h2
  have first := plan.upper_on_visit visit h1 left
  have last := plan.upper_on_visit visit h2 right
  simp only [decide_eq_true_eq] at cap
  omega

private theorem after (site : q.code[pred]? = some (.step (.bin .add dst x y) yes no))
    (step : RawStep q policy pred s pc t) :
    ∃ a b, readArg s x = .ok a ∧ readArg s y = .ok b ∧ t = s.set! dst (some (.word (a+b))) := by
  cases step with
  | op issued raw =>
    cases Option.some.inj (site.symm.trans issued)
    obtain ⟨_,left,ran⟩ := Result.bind_ok raw
    obtain ⟨_,right,done⟩ := Result.bind_ok ran
    cases done
    exact ⟨_,_,left,right,rfl⟩
  | scheduled issued observed =>
    cases Option.some.inj (site.symm.trans issued)
    cases observed
  | denied issued observed =>
    cases Option.some.inj (site.symm.trans issued)
    cases observed
  | jump issued | windowRefused issued | call issued _ _ => cases Option.some.inj (site.symm.trans issued)

theorem added (hit : q.code[pred]? = some ins) (cert : addend fits pred x y ins) (step : RawStep q policy pred s pc t)
    (safe : ∀ u v a b, fits pred u v → readArg s u = .ok a → readArg s v = .ok b → (a+b).toNat = a.toNat+b.toNat)
    (left : readArg t x = .ok a) (right : readArg t y = .ok b) : a ≤ b := by
  by_cases same : x = y
  · subst y
    cases Except.ok.inj (left.symm.trans right)
    exact UInt64.le_refl _
  obtain ⟨dst,u,v,yes,no,rfl,rfl,either,fit⟩ := unpack cert
  obtain ⟨first,last,rx,ry,rfl⟩ := after hit step
  rw [readArg_set_word_other _ same] at left
  have sum := safe _ _ _ _ fit rx ry
  rw [readArg_written right,UInt64.le_iff_toNat_le,sum]
  rcases either with rfl | rfl
  · cases Except.ok.inj (left.symm.trans rx); omega
  · cases Except.ok.inj (left.symm.trans ry); omega

private theorem found {o : Option α} (h : o.any f) : ∃ x, o = some x ∧ f x = true := by
  cases o <;> simp_all

private theorem ordered (cert : direct plan pc x y) (visit : Visit (RawStep q policy) start pc t)
    (left : readArg t x = .ok a) (right : readArg t y = .ok b) : a ≤ b := by
  cases visit with
  | entry => simp [direct] at cert
  | next path step =>
    obtain ⟨c,_,known⟩ := found (Bool.and_eq_true_iff.mp cert).2
    obtain ⟨i,at_,bound⟩ := found known
    obtain ⟨ins,hit,fit⟩ := found bound
    rw [c.input_eq] at at_
    have eq := sole step at_ (Array.getElem?_eq_some_iff.mp hit).1
    subst i
    exact added hit fit step (fun _ _ _ _ ok a b =>
      noWrap path ok a b) left right

end Addition

private theorem minimum_le {s : Slots} (read : readArg s a = .ok w) : minimum a ≤ w := by
  cases a with
  | reg => exact UInt64.zero_le
  | lit n =>
    change Except.ok n = Except.ok w at read
    cases read
    exact UInt64.le_refl _

theorem Plan.comparison_on_visit (plan : Plan proc) (trace : Analysis.Visit (RawStep proc policy) start pc s)
    (decided : plan.comparison? pc cmp x y = some take)
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) : cmp.eval a b = take := by
  unfold Plan.comparison? at decided
  split at decided
  · rename_i h
    cases decided
    rw [h.1,IR.Cmp.eval,decide_eq_true_eq]
    exact Addition.ordered h.2 trace left right
  cases hx : plan.upper? pc x with
  | none => simp [hx] at decided
  | some m =>
    cases hy : plan.upper? pc y with
    | none => simp [hx,hy] at decided
    | some n =>
      apply cmp.onIntervals_sound (minimum_le left) (le_ceiling (plan.upper_on_visit trace hx left))
        (minimum_le right) (le_ceiling (plan.upper_on_visit trace hy right))
      simpa [hx,hy] using decided

theorem Plan.comparison_sound (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (decided : plan.comparison? pc cmp x y = some take)
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) : cmp.eval a b = take := by
  obtain ⟨_,trace⟩ := reach.history
  exact plan.comparison_on_visit trace.toRaw decided left right

theorem Plan.value_fits (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.admits pc arg layout = true) (value : readArg s arg = .ok w) : w ≤ layout.maxValue := by
  cases arg with
  | lit => contradiction
  | reg j =>
    cases found : plan.bound? pc j with
    | none => simp [Plan.admits,found] at hit
    | some cap =>
      simp [Plan.admits,found] at hit
      exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (plan.upper_bound (a := .reg j) reach found value) hit)

end Vive.Core.StoredWord
