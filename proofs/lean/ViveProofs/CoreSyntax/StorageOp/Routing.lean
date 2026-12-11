-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Deferred

/-! Commands under either container namespace use their storage
    reader. Unknown verbs in those namespaces refuse as malformed. -/
namespace ViveProofs.CoreSyntax.StorageOp.Container
open Vive.Core.Check (resolveOp resolveOrdinaryOp resolveStorageOp resolveKeyOp
  resolveSparseOp resolveBufferOp malformedInstruction)
open Vive.Source.StorageOp (group? sections slotOps bufferOps)

private theorem container_group (h : Container k) (hit : group? k = some g) :
    g = .slot ∨ g = .buffer := by
  have known : ∀ s ∈ sections, ∀ f ∈ s.families, ∀ key ∈ f.verbs, Container key →
      s.group = .slot ∨ s.group = .buffer := by decide +kernel
  obtain ⟨s,hs,rfl,f,hf,hk⟩ := Vive.Source.StorageOp.group_mem hit
  exact known s hs f hf k hk h

private theorem absent (none_ : group? k = none) (s : Vive.Source.StorageOp.Section) (hs : s ∈ sections)
    (known : ∃ f ∈ s.families, name ∈ f.verbs) : k ≠ name := by
  rintro rfl
  have := Vive.Source.StorageOp.isVerb_iff.mpr ⟨s,hs,known⟩
  simp [Vive.Source.StorageOp.isVerb,none_] at this

private theorem unknown (none_ : group? k = none) :
    resolveStorageOp rs s (k::xs) = malformedInstruction (k::xs) := by
  have sparse : resolveSparseOp rs s (k::xs) = malformedInstruction (k::xs) := by
    have mem : slotOps ∈ sections := by simp [sections,Vive.Source.StorageOp.moreOps]
    conv => lhs; expose_reader
    dsimp only
    repeat' rw [dif_neg (absent none_ slotOps mem (by decide))]
  have buffer : resolveBufferOp s (k::xs) = malformedInstruction (k::xs) := by
    have mem : bufferOps ∈ sections := by simp [sections,Vive.Source.StorageOp.moreOps]
    conv => lhs; expose_reader
    dsimp only
    repeat' rw [dif_neg (absent none_ bufferOps mem (by decide))]
  unfold resolveStorageOp
  split <;> simp only [sparse,buffer] <;> rfl

theorem resolve (h : Container k) :
    resolveOp p s (k::xs) = resolveStorageOp p.records s (k::xs) := by
  rw [h.direct.ordinary]
  cases hit : group? k with
  | some g =>
    rcases container_group h hit with rfl | rfl
    · simp only [resolveOrdinaryOp,List.headD_cons,hit]
    · simp only [resolveOrdinaryOp,List.headD_cons,hit]
      conv => lhs; expose_reader
      dsimp only
      repeat' rw [dif_neg (h.avoids (by decide))]
  | none =>
    rw [unknown hit]
    simp only [resolveOrdinaryOp,List.headD_cons,hit]
    conv => lhs; expose_reader
    dsimp only
    repeat' rw [dif_neg (h.avoids (by decide))]
    conv => lhs; expose_reader
    dsimp only
    repeat' rw [dif_neg (h.avoids (by decide))]

end ViveProofs.CoreSyntax.StorageOp.Container
