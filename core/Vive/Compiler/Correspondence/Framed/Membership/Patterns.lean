-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Membership.Masks

/-! The ordinary equality chain, dynamic interval and
    constant-guard form decide mathematical membership. -/
namespace Vive.Compiler.Correspondence.Framed.Collection
open Core Reference

def chain (x : Arg) (yes : Nat) (tail_ : Code) : List Nat → Code
  | [] => tail_
  | k :: ks => .test .eq x (.lit (UInt64.ofNat k)) (.done yes) (chain x yes tail_ ks)

theorem Code.test_eval (l : readArg s a = .ok x) (r : readArg s b = .ok y) :
    (Code.test cmp a b yes no).eval s = if cmp.eval x y then yes.eval s else no.eval s := by
  exact Code.test_run l r

private theorem key_eq {x : UInt64} (h : k < UInt64.size) : (x == UInt64.ofNat k) = true ↔ x.toNat = k := by
  rw [beq_iff_eq,← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' h]

theorem chain_eval (keys : List Nat) (bound : ∀ k ∈ keys, k < UInt64.size) (arg : readArg s x = .ok value) :
    (chain x yes tail_ keys).eval s = if value.toNat ∈ keys then .ok yes else tail_.eval s := by
  induction keys with
  | nil => simp [chain]
  | cons k ks ih =>
    rw [chain,Code.test_eval arg (show readArg s (.lit (UInt64.ofNat k)) = .ok (UInt64.ofNat k) from rfl)]
    have rest := ih (fun v h => bound _ (.tail _ h))
    have head := key_eq (x := value) (bound k (.head _))
    simp only [IR.Cmp.eval,head,rest,List.mem_cons]
    by_cases h : value.toNat = k <;> simp [h,Code.eval,Code.run]

def between (x lo hi : Arg) (yes no : Nat) (inclusive : Bool) : Code :=
  .test .le lo x (.test (if inclusive then .le else .lt) x hi (.done yes) (.done no)) (.done no)

theorem between_eval (arg : readArg s x = .ok value) (l : readArg s lo = .ok low) (r : readArg s hi = .ok high) :
    (between x lo hi yes no inclusive).eval s =
      .ok (if low.toNat ≤ value.toNat ∧ below value.toNat high.toNat inclusive then yes else no) := by
  rw [between,Code.test_eval l arg,Code.test_eval arg r]
  cases inclusive <;>
    simp only [below,Bool.false_eq_true,↓reduceIte,IR.Cmp.eval,decide_eq_true_eq,UInt64.lt_iff_toNat_lt,
      UInt64.le_iff_toNat_le,Code.eval,Code.run] <;> split <;> simp_all <;> split <;> first | rfl | omega

def closed (x : Arg) (yes no : Nat) : Interval → Code
  | .empty => .test .lt (.lit 0) (.lit 0) (.done yes) (.done no)
  | .through b => .test .le x (.lit (UInt64.ofNat b)) (.done yes) (.done no)
  | .after a b => .test .lt (.lit (UInt64.ofNat a)) x
      (.test .le x (.lit (UInt64.ofNat b)) (.done yes) (.done no)) (.done no)

def bounded : Interval → Prop
  | .empty => True
  | .through b => b < UInt64.size
  | .after a b => a < UInt64.size ∧ b < UInt64.size

instance : Decidable (bounded i) := by cases i <;> unfold bounded <;> infer_instance
instance : Decidable (Interval.contains x i) := by cases i <;> unfold Interval.contains <;> infer_instance

theorem closed_eval (bound : bounded i) (arg : readArg s x = .ok value) :
    (closed x yes no i).eval s = .ok (if i.contains value.toNat then yes else no) := by
  have lit : ∀ n, readArg s (.lit (UInt64.ofNat n)) = .ok (UInt64.ofNat n) := fun _ => rfl
  cases i with
  | empty => rfl
  | through b =>
    rw [closed,Code.test_eval arg (lit b)]
    simp only [IR.Cmp.eval,decide_eq_true_eq,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' bound,Interval.contains,Code.eval,Code.run]
    split <;> rfl
  | after a b =>
    rw [closed,Code.test_eval (lit a) arg,Code.test_eval arg (lit b)]
    simp only [IR.Cmp.eval,decide_eq_true_eq,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,
      UInt64.toNat_ofNat_of_lt' bound.1,UInt64.toNat_ofNat_of_lt' bound.2,Interval.contains,Code.eval,Code.run]
    split <;> simp_all <;> split <;> first | rfl | omega

namespace Pattern

def decideAt (s : Slots) (x : Nat) : Pattern Arg Nat → Result Bool
  | .words keys _ | .bytes keys _ => .ok (decide (x ∈ keys))
  | .constants lo hi inclusive => .ok (decide (lo ≤ x ∧ below x hi inclusive))
  | .bounds lo hi inclusive => do
    let a ← readArg s lo
    let b ← readArg s hi
    return decide (a.toNat ≤ x ∧ below x b.toNat inclusive)

def branches (x : Arg) (yes no : Nat) : Pattern Arg Nat → Code
  | .bytes keys (some m) => m.branches keys x yes no
  | .bytes keys none => chain x yes (.test .lt (.lit 0) (.lit 0) .never (.done no)) keys
  | .words keys jmp => chain x yes (if jmp then .jump (.done no) else .done no) keys
  | .constants lo hi inclusive => closed x yes no (interval lo hi inclusive)
  | .bounds lo hi inclusive => between x lo hi yes no inclusive

def Valid (x : Arg) : Pattern Arg Nat → Prop
  | .bytes keys (some m) => m.Valid keys x
  | .bytes keys none | .words keys _ => ∀ k ∈ keys, k < UInt64.size
  | .constants lo hi inclusive => bounded (interval lo hi inclusive)
  | .bounds .. => True

instance : Decidable (Valid x t) := by unfold Valid; split <;> infer_instance

theorem Valid.answer {pat : Pattern Arg Nat} (valid : pat.Valid x)
    (arg : readArg s x = .ok value) (truth : pat.decideAt s value.toNat = .ok v) :
    (pat.branches x yes no).eval s = .ok (if v then yes else no) := by
  cases pat with
  | bytes keys layout =>
    cases truth
    cases layout with
    | none =>
      rw [branches,chain_eval keys valid arg]
      simp only [decide_eq_true_eq]
      split <;> rfl
    | some m =>
      simpa only [branches,decide_eq_true_eq] using Bitmap.Valid.answer valid arg
  | words keys jmp =>
    cases truth
    rw [branches,chain_eval keys valid arg]
    cases jmp <;> simp only [Bool.false_eq_true,↓reduceIte,Code.eval,Code.run,decide_eq_true_eq] <;> split <;> rfl
  | constants lo hi inclusive =>
    cases truth
    simp only [branches,closed_eval valid arg,interval_iff,decide_eq_true_eq]
  | bounds lo hi inclusive =>
    obtain ⟨_,left,rest⟩ := Result.bind_ok truth
    obtain ⟨_,right,eq⟩ := Result.bind_ok rest
    cases eq
    simp only [branches,between_eval arg left right,decide_eq_true_eq]

end Pattern
end Vive.Compiler.Correspondence.Framed.Collection
