-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Membership
import Vive.Compiler.Correspondence.Framed.Membership.Code

/-! Word selection and the masked bit index of a literal byte set.
    The Core shift uses the low six bits of the subject. -/
namespace Vive.Compiler.Correspondence.Framed.Collection
open Core

theorem mask_bound (values : List Nat) : mask chunk values < UInt64.size := by
  induction values with
  | nil => simp [mask,UInt64.size]
  | cons k ks ih =>
    rw [mask]
    split
    · apply Nat.or_lt_two_pow (n := 64) _ ih
      rw [Nat.one_shiftLeft]
      exact Nat.pow_lt_pow_of_lt (by decide) (by omega)
    · exact ih

def bit (value index : UInt64) := IR.Bin.band.eval (IR.Bin.shr.eval value index) 1

theorem bit_selected (keys : List Nat) (x : UInt64) :
    IR.Cmp.lt.eval 0 (bit (UInt64.ofNat (mask (x.toNat/64) keys)) x) = true ↔ x.toNat ∈ keys := by
  rw [←mask_iff]
  simp only [bit,IR.Cmp.eval,IR.Bin.eval,decide_eq_true_eq,UInt64.lt_iff_toNat_lt,UInt64.toNat_and,
    UInt64.toNat_shiftRight,UInt64.toNat_mod,UInt64.toNat_ofNat_of_lt' (mask_bound keys),Nat.testBit,bne_iff_ne]
  change 0 < ((mask (x.toNat/64) keys >>> (x.toNat % 64 % 64)) &&& 1) ↔ _
  rw [Nat.mod_mod,Nat.and_comm]
  omega

open Reference

def extract (mask subject : Arg) (out yes no : Nat) (jump : Bool) : Code :=
  .put out (.binary .shr mask subject) <|
    .put out (.binary .band (.reg out) (.lit 1)) <|
      .test .lt (.lit 0) (.reg out) (if jump then .jump (.done yes) else .done yes) (.done no)

theorem extract_eval {input : Inputs} (literals : ∀ n, input (.lit n) = .ok n) (subject : input key = .ok x)
    (selected : input payload = .ok (UInt64.ofNat (mask (x.toNat/64) keys))) :
    (extract payload key out yes no jmp).run input = .ok (if x.toNat ∈ keys then yes else no) := by
  let m := UInt64.ofNat (mask (x.toNat/64) keys)
  let shifted := IR.Bin.shr.eval m x
  let after : Inputs := input.store out shifted
  have shift : (Compute.binary .shr payload key).run input = .ok shifted := by simp only [Compute.run,selected,subject]; rfl
  have index : (Compute.binary .band (.reg out) (.lit 1)).run after = .ok (bit m x) := by
    simp [Compute.run,after,Inputs.store,literals]; rfl
  let done := after.store out (bit m x)
  have zero : done (.lit 0) = .ok 0 := by simp [done,after,Inputs.store,literals]
  have found : done (.reg out) = .ok (bit m x) := by simp [done,Inputs.store]
  unfold extract
  rw [Code.put_run shift,Code.put_run index,Code.test_run zero found]
  have truth : IR.Cmp.lt.eval 0 (bit m x) = true ↔ x.toNat ∈ keys := bit_selected keys x
  cases jmp <;> simp only [truth,Bool.false_eq_true,↓reduceIte,Code.run] <;> split <;> rfl

def groups (keys : List Nat) (key : Arg) (dst : Nat) (body : Code) (chunk : Nat) : Nat → Code
  | 0 => .put dst (.constant (UInt64.ofNat (mask chunk keys))) body
  | n+1 =>
    .test .lt key (.lit (UInt64.ofNat (64*(chunk+1))))
      (.put dst (.constant (UInt64.ofNat (mask chunk keys))) (.jump body)) (groups keys key dst body (chunk+1) n)

private theorem load (value : UInt64) :
    (Code.put dst (.constant value) next).run read_ = next.run (Inputs.store read_ dst value) := rfl

theorem select_mask {input : Inputs} (literals : ∀ n, input (.lit n) = .ok n) (subject : input key = .ok x)
    (extent : 64*(first+n+1) < UInt64.size) (low : first ≤ x.toNat/64) (high : x.toNat/64 ≤ first+n) :
    (groups keys key dst body first n).run input = body.run (input.store dst (UInt64.ofNat (mask (x.toNat/64) keys))) := by
  induction n generalizing first with
  | zero => rw [show x.toNat/64 = first by omega]; rfl
  | succ n ih =>
    rw [groups,Code.test_run subject (literals _)]
    have small : 64*(first+1) < UInt64.size := by omega
    simp only [IR.Cmp.eval,decide_eq_true_eq,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' small]
    split
    · rw [show x.toNat/64 = first by omega,load]
      rfl
    · exact ih (by omega) (by omega) (by omega)

namespace Bitmap

abbrev Valid (m : Bitmap Nat) (keys : List Nat) (key : Arg) :=
  0 < m.count ∧ 64*m.count < UInt64.size ∧ (∀ k ∈ keys, k < 64*m.count) ∧
    (m.payload? = none → m.count = 1) ∧ ∀ dst ∈ m.payload?.toList, key ≠ .reg dst

def selected (m : Bitmap Nat) (keys : List Nat) (key : Arg) (yes no : Nat) :=
  match m.payload? with
  | none => extract (.lit <| UInt64.ofNat (mask 0 keys)) key m.bit yes no m.jump
  | some dst => groups keys key dst (extract (.reg dst) key m.bit yes no m.jump) 0 (m.count-1)

private theorem Valid.inside {m : Bitmap Nat} (valid : m.Valid keys key) (arg : readArg s key = .ok x)
    (in_ : x.toNat < 64*m.count) :
    (m.selected keys key yes no).eval s = .ok (if x.toNat ∈ keys then yes else no) := by
  obtain ⟨pos,width,_,single,apart⟩ := valid
  have lit : ∀ n, readArg s (.lit n) = .ok n := fun _ => rfl
  unfold selected Code.eval
  cases h : m.payload? with
  | none =>
    have ct := single h
    have idx : x.toNat/64 = 0 := by omega
    exact extract_eval lit arg (by rw [idx]; rfl)
  | some dst =>
    dsimp only
    have ne := apart dst (by simp [h])
    rw [select_mask lit arg (by omega) (by omega) (by omega)]
    apply extract_eval (x := x)
    · intro k; simp [Inputs.store,lit]
    · simpa [Inputs.store,ne] using arg
    · simp [Inputs.store]

def branches (m : Bitmap Nat) (keys : List Nat) (key : Arg) (yes no : Nat) : Code :=
  .test .lt key (.lit (UInt64.ofNat (64*m.count))) (m.selected keys key yes no) (.done no)

/-- All keys outside the covered groups miss. Within a group the
    loaded mask and shift index select exactly the written bytes. -/
theorem Valid.answer {m : Bitmap Nat} (valid : m.Valid keys key) (arg : readArg s key = .ok x) :
    (m.branches keys key yes no).eval s = .ok (if x.toNat ∈ keys then yes else no) := by
  have lit : ∀ n, readArg s (.lit n) = .ok n := fun _ => rfl
  unfold branches Code.eval
  rw [Code.test_run arg (lit _)]
  simp only [IR.Cmp.eval,decide_eq_true_eq,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' valid.2.1]
  split
  · exact valid.inside arg (by assumption)
  · rename_i outside
    have missing : x.toNat ∉ keys := fun h => outside (valid.2.2.1 _ h)
    rw [if_neg missing]
    rfl

end Bitmap

end Vive.Compiler.Correspondence.Framed.Collection
