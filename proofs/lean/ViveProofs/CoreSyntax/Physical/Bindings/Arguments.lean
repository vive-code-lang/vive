-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Bindings

/-! A binding either supplies all type arguments or selects one
    receiver followed by one or more placeholder arguments. -/
namespace ViveProofs.CoreSyntax.Physical.Bindings
open Vive.Frontend (bindingArguments)

inductive Arguments : List String → List String → Nat → Prop
  | fixed (fully : "_" ∉ args) : Arguments args args 0
  | receiver (key : first ≠ "_") (more : rest ≠ []) (open_ : ∀ x ∈ rest, x = "_") :
      Arguments (first::rest) [first] rest.length

private theorem markers (xs : List String) (h : ∀ x ∈ xs, x = "_") : xs = List.replicate xs.length "_" := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have first : a = "_" := h a (by simp)
    have rest := ih (fun x m => h x (by simp [m]))
    rw [List.length_cons,List.replicate_succ]
    subst a
    exact congrArg ("_" :: ·) rest

theorem Arguments.arity (a : Arguments raw types n) : raw.length = types.length + n := by
  cases a <;> simp [Nat.add_comm]

theorem Arguments.opened (a : Arguments raw types n) (open_ : 0 < n) :
    ∃ r, r ≠ "_" ∧ raw = r::List.replicate n "_" ∧ types = [r] := by
  cases a with
  | fixed => omega
  | receiver key _ rest => exact ⟨_,key,congrArg (_ :: ·) (markers _ rest),rfl⟩

theorem Arguments.read (h : Arguments args types count) : bindingArguments args = .ok (types,count) := by
  cases h with
  | fixed plain => simp [bindingArguments,plain]; rfl
  | @receiver first rest key more open_ =>
    have used : "_" ∈ rest := by
      cases rest with
      | nil => contradiction
      | cons x xs => rw [open_ x (by simp)]; simp
    simp [bindingArguments,used,key,more,pure,Except.pure,bind,Except.bind]
    exact open_

theorem arguments_iff : bindingArguments args = .ok (types,count) ↔ Arguments args types count := by
  refine ⟨fun h => ?_,Arguments.read⟩
  by_cases has : "_" ∈ args
  · cases args with
    | nil => contradiction
    | cons first rest =>
      simp [bindingArguments,has] at h
      split at h
      · rename_i active
        cases h
        exact .receiver active.1.1 active.1.2 active.2
      · cases h
  · simp [bindingArguments,has,pure,Except.pure] at h
    obtain ⟨rfl,rfl⟩ := h
    exact .fixed has

end ViveProofs.CoreSyntax.Physical.Bindings
