-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Variants.Masks

/-! The actual slot after a construction, test or other operation.
    Refusal and success use the same frame-preservation proof. -/
namespace Vive.Core.Optimizer.Variants
open Reference

def Action.Agrees (i : Nat) (s : Slots) (ok : Bool) (t : Slots) : Action → Prop
  | .write tag => Holds i (arm tag) t
  | .test tag => ∃ n, active s i = some n ∧ (n == tag) = ok
  | .other => True

theorem constructed (s : Slots) (i : Nat) (x : UInt64) (fields : List Value) :
    Holds i (arm x.toNat) (s.set! i (some (.record (.word x :: fields)))) := by
  intro n h
  by_cases inside : i < s.size <;> simp [active,tag,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,inside] at h
  simpa using h

theorem examined (raw : runOp policy s m (.caseOf src tag_ fields borrowed) = .ok out) :
    ∃ n, active s src = some n ∧ (n == tag_) = out.ok := by
  obtain ⟨⟨n,p⟩,read,done⟩ := Result.bind_ok raw
  refine ⟨n,observed read,?_⟩
  dsimp only at done
  split at done <;> cases done <;> simp_all

theorem primitive (raw : runOp policy s m op = .ok out) :
    Action.Agrees i s out.ok out.slots (action i op) := by
  cases op <;> try trivial
  case inject dst tag fs =>
    simp only [action]
    split <;> try trivial
    rename_i hit
    obtain ⟨p,_,done⟩ := Result.bind_ok raw
    cases done
    cases beq_iff_eq.mp hit
    exact constructed _ _ _ _
  case caseOf src tag fs b =>
    simp only [action]
    split <;> try trivial
    rename_i hit
    cases beq_iff_eq.mp hit
    exact examined raw

private theorem copied (same : t[i]? = s[i]?) (p : Holds i mask s) : Holds i mask t := by
  intro n read
  exact p n (by simpa only [active,←same] using read)

private theorem chosen (n_ : active s i = some n) (fit : tags.testBit n) (eq : (n == tag_) = ok) :
    let selected := if ok then tags &&& arm tag_ else remove tags tag_
    selected ≠ 0 ∧ Holds i selected s := by
  have bit : (if ok then tags &&& arm tag_ else remove tags tag_).testBit n = true := by
    cases ok
    · exact remaining fit (by simpa using eq)
    · cases beq_iff_eq.mp eq
      simp [Nat.testBit_and,fit]
  exact ⟨nonzero bit, fun k h => Option.some.inj (n_.symm.trans h) ▸ bit⟩

theorem refined (h : Holds i tags s) (valid : Holds i all t)
    (ran : Action.Agrees i s ok t (action i op))
    (keep : CallFrame.keeps {} i ok op → t[i]? = s[i]?) :
    ∃ mask, refine i all tags op ok = some mask ∧ Holds i mask t := by
  have after {mask} (m : Holds i mask s) :
      Holds i (if mask != all && CallFrame.keeps {} i ok op then mask else all) t := by
    split
    · rename_i held
      exact copied (keep (Bool.and_eq_true_iff.mp held).2) m
    · exact valid
  cases act : action i op <;> rw [act] at ran
  case write n => exact ⟨_,by rw [refine,act],ran⟩
  case test tag =>
    obtain ⟨n,read,eq⟩ := ran
    obtain ⟨nz,hold⟩ := chosen read (h n read) eq
    exact ⟨_,by simp [refine,act,nz],after hold⟩
  case other => exact ⟨_,by rw [refine,act],after h⟩

end Vive.Core.Optimizer.Variants
