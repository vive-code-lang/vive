-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.WordOp.Meaning

/-! The final word reader delegates to storage when the word
    count and opcode do not select a word operation. -/
namespace ViveProofs.CoreSyntax.StorageOp.WordOp
open Vive.Core
open Check (resolveWordOp)
open SystemOp (CompareCode typed_iff word_iff)
open Header (bind_iff)

theorem Computation.read (h : Computation s ws op) : resolveWordOp p s ws = .ok op := by
  delta resolveWordOp
  cases h with
  | binary code dst x y =>
    dsimp only
    simp only [binary_iff.mpr code,typed_iff.mpr dst,word_iff.mpr x,word_iff.mpr y,bind,Except.bind,pure,Except.pure]
  | compare code x y =>
    dsimp only
    simp only [Check.wordCmp,CompareCode.read_iff.mpr code,word_iff.mpr x,word_iff.mpr y,bind,Except.bind,pure,Except.pure]
  | nonzero dst x u v =>
    dsimp only
    simp only [typed_iff.mpr dst,word_iff.mpr x,word_iff.mpr u,word_iff.mpr v,bind,Except.bind,pure,Except.pure]
  | select code dst x y u v =>
    obtain ⟨cmp,tag,found⟩ := select_iff.mpr code
    dsimp only
    simp only [tag,found,typed_iff.mpr dst,word_iff.mpr x,word_iff.mpr y,word_iff.mpr u,word_iff.mpr v,bind,Except.bind,pure,Except.pure]

theorem resolve_iff : resolveWordOp p s ws = .ok op ↔ Meaning p.records s ws op := by
  constructor
  · intro ok
    unfold resolveWordOp at ok
    dsimp only at ok
    split at ok
    · obtain ⟨_,i,ok⟩ := bind_iff.mp ok
      obtain ⟨_,x,ok⟩ := bind_iff.mp ok
      obtain ⟨_,v,ok⟩ := bind_iff.mp ok
      obtain ⟨_,u,ok⟩ := bind_iff.mp ok
      cases ok
      exact .inl (.nonzero (typed_iff.mp i) (word_iff.mp x) (word_iff.mp u) (word_iff.mp v))
    · split at ok
      next c tag =>
        split at ok
        next cmp found =>
          obtain ⟨_,i,ok⟩ := bind_iff.mp ok
          obtain ⟨_,x,ok⟩ := bind_iff.mp ok
          obtain ⟨_,y,ok⟩ := bind_iff.mp ok
          obtain ⟨_,u,ok⟩ := bind_iff.mp ok
          obtain ⟨_,v,ok⟩ := bind_iff.mp ok
          cases ok
          exact .inl (.select (select_iff.mp ⟨c,tag,found⟩) (typed_iff.mp i) (word_iff.mp x)
            (word_iff.mp y) (word_iff.mp u) (word_iff.mp v))
        next => exact .inr (Storage.resolve_iff.mp ok)
      next => exact .inr (Storage.resolve_iff.mp ok)
    · split at ok
      next fn found =>
        obtain ⟨_,i,ok⟩ := bind_iff.mp ok
        obtain ⟨_,x,ok⟩ := bind_iff.mp ok
        obtain ⟨_,y,ok⟩ := bind_iff.mp ok
        cases ok
        exact .inl (.binary (binary_iff.mp found) (typed_iff.mp i) (word_iff.mp x) (word_iff.mp y))
      next => exact .inr (Storage.resolve_iff.mp ok)
    · split at ok
      next cmp found =>
        obtain ⟨_,x,ok⟩ := bind_iff.mp ok
        obtain ⟨_,y,ok⟩ := bind_iff.mp ok
        cases ok
        exact .inl (.compare (CompareCode.read_iff.mp found) (word_iff.mp x) (word_iff.mp y))
      next => exact .inr (Storage.resolve_iff.mp ok)
    · exact .inr (Storage.resolve_iff.mp ok)
  · rintro (cmd | storage)
    · exact cmd.read
    · obtain ⟨k,a,rfl,t⟩ := Storage.tagged storage
      rw [t.words]
      exact Storage.resolve_iff.mpr storage

end ViveProofs.CoreSyntax.StorageOp.WordOp
