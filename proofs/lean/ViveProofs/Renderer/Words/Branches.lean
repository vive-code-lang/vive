-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Branches
import Vive.Core.StoredWordBounds

/-! An erased post-addition overflow guard. All incoming edges compute
    a sum within the word range. The smaller operand still denotes its
    original value when the comparison is reached. -/
namespace ViveProofs.Renderer.Words.Branches
open Vive.Core Reference Native.ScalarC.Branches
open Vive.Analysis (Visit)
variable {q : CheckedProc} {policy : RunPolicy} {pc pred dst : Nat} {s t : Slots} {plan : StoredWord.Plan q}
variable {x y z : Arg} {a b v w : UInt64}

private theorem enters (step : RawStep q policy pred s pc t) :
    ∃ ins, q.code[pred]? = some ins ∧ reaches pc ins := by
  cases step <;> refine ⟨_,by assumption,?_⟩ <;> simp [reaches] <;> split <;> simp

private theorem incoming (cert : followsAdd q fits pc left right)
    (hit : q.code[pred]? = some ins) (at_ : reaches pc ins) : addend fits pred left right ins := by
  have member : (ins,pred) ∈ q.code.toList.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simpa using hit)
  have all := (Bool.and_eq_true_iff.mp cert).2
  have h := List.all_eq_true.mp all (ins,pred) member
  simpa [at_] using h

private theorem unpack (has : addend fits pred left right ins) :
    ∃ dst x y yes no, ins = .step (.bin .add dst x y) yes no ∧
      right = .reg dst ∧ (left = x ∨ left = y) ∧ fits pred x y := by
  unfold addend at has
  split at has <;> try contradiction
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at has
  exact ⟨_,_,_,_,_,rfl,has.1.1,has.1.2,has.2⟩

private theorem addition (visit : Visit (RawStep q policy) start pred s) (fits : fitsSum plan pred x y)
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) : (a+b).toNat = a.toNat+b.toNat := by
  rw [UInt64.toNat_add]
  apply Nat.mod_eq_of_lt
  rcases Bool.or_eq_true_iff.mp fits with cap | gap
  · unfold intervals at cap
    split at cap <;> try contradiction
    rename_i cap1 cap2 h1 h2
    have first := plan.upper_on_visit visit h1 left
    have last := plan.upper_on_visit visit h2 right
    simp only [decide_eq_true_eq] at cap
    omega
  · exact GapPlan.Comparison.fits visit left right gap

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

private theorem wrote (read : readArg (s.set! dst (some (.word v))) (.reg dst) = .ok w) : w = v := by
  by_cases inside : dst < s.size
  · simpa [readArg,liveAt,Array.set!_eq_setIfInBounds,inside,bind,Except.bind,pure,Except.pure] using read.symm
  · have missing : (s.set! dst (some (.word v)))[dst]? = none := Array.getElem?_eq_none (by simp; omega)
    simp only [readArg,liveAt,missing] at read
    contradiction

private theorem kept (different : x ≠ .reg dst) : readArg (s.set! dst (some (.word v))) x = readArg s x := by
  cases x with
  | lit => rfl
  | reg i =>
    have neq : dst ≠ i := fun h => different (by rw [h])
    simp [readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne neq]

theorem monotoneStep (cert : followsAdd q fits pc x y) (step : RawStep q policy pred s pc t)
    (safe : ∀ u v a b, fits pred u v → readArg s u = .ok a → readArg s v = .ok b → (a+b).toNat = a.toNat+b.toNat)
    (left : readArg t x = .ok a) (right : readArg t y = .ok b) : a ≤ b := by
  by_cases same : x = y
  · subst y
    cases Except.ok.inj (left.symm.trans right)
    exact UInt64.le_refl _
  obtain ⟨ins,hit,edge⟩ := enters step
  obtain ⟨dst,u,v,yes,no,rfl,rfl,either,fit⟩ := unpack (incoming cert hit edge)
  obtain ⟨first,last,rx,ry,rfl⟩ := after hit step
  rw [kept same] at left
  have sum := safe _ _ _ _ fit rx ry
  rw [wrote right,UInt64.le_iff_toNat_le,sum]
  rcases either with rfl | rfl
  · cases Except.ok.inj (left.symm.trans rx); omega
  · cases Except.ok.inj (left.symm.trans ry); omega

theorem monotone (cert : afterAdd plan pc x y) (visit : Visit (RawStep q policy) start pc t)
    (left : readArg t x = .ok a) (right : readArg t y = .ok b) : a ≤ b := by
  cases visit with
  | entry => simp [afterAdd,followsAdd] at cert
  | next path step =>
    exact monotoneStep cert step (fun _ _ _ _ fit a b => addition path fit a b) left right

theorem decided (cert : decision plan pc cmp x y = some flag) (visit : Visit (RawStep q policy) start pc t)
    (left : readArg t x = .ok a) (right : readArg t y = .ok b) : cmp.eval a b = flag := by
  cases first : plan.comparison? pc cmp x y with
  | some dir =>
    simp [decision,first] at cert
    exact cert ▸ plan.comparison_on_visit visit first left right
  | none =>
    simp only [decision,first] at cert
    split at cert
    · rename_i h
      cases cert
      rw [h.1,IR.Cmp.eval,decide_eq_true_eq]
      exact monotone h.2 visit left right
    · exact GapPlan.Comparison.decides visit left right cert

end ViveProofs.Renderer.Words.Branches
