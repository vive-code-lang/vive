-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Authored.Scope
import ViveProofs.CoreSyntax.Body.Parallel
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Capture
import ViveProofs.CoreSyntax.Body.Calls

/-! Parallel captures and scalar result temporaries are
    private slots whose names occupy several lexical tokens. -/
namespace ViveProofs.CoreSyntax.StorageOp.Authored
open Vive.Core
open Vive.Frontend (parallelInputs)
open Vive.Frontend.Body (appendParallel)
open Body (forIn_keeps)
open Ebnf.StorageCall.Parallel (Copying inputs_iff)

private theorem internalNames (h : Copying p ln seen n xs fresh ys) : SlotNames fresh := by
  induction h with
  | nil => simp [SlotNames]
  | place _ _ ih => exact ih
  | share _ _ ih =>
    intro slot mem
    rcases List.mem_cons.mp mem with rfl | rest
    · right; reserved_word "shared"
    · exact ih slot rest

private theorem parallel (start : Locals p) : Locals (parallelInputs p seen args ln).1 := by
  obtain ⟨_,copy,h⟩ := inputs_iff.mp (Prod.eta (parallelInputs p seen args ln)).symm
  rw [←h]
  exact SlotNames.append start (internalNames copy)

theorem concurrent (start : Locals p) (h : appendParallel resolve p ln args = .ok q) : Locals q := by
  unfold appendParallel at h
  obtain ⟨⟨_,_⟩,_,h⟩ := Result.bind_ok h
  obtain ⟨⟨_,_⟩,_,h⟩ := Result.bind_ok h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  cases h
  exact parallel (parallel start)

private abbrev CallState := MProd (Array String) (MProd Proc (Array (String × String)))

private theorem stage (start : Locals p) (h : Syntax.stageResults p line name args edge emit = .ok q) : Locals q := by
  unfold Syntax.stageResults at h
  simp only [pure_bind] at h
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  obtain ⟨state,loop,h⟩ := Result.bind_ok h
  have first : Locals state.2.1 := by
    apply forIn_keeps (inv := fun s : CallState => Locals s.2.1) _ _ loop
    · exact start
    · intro x s prev tr ok
      split at ok
      · split at ok
        · contradiction
        · cases ok
          apply SlotNames.push prev
          right; reserved_word "result"
      · cases ok; exact prev
  split at h
  · obtain ⟨_,_,h⟩ := Result.bind_ok h
    cases h; exact first
  · obtain ⟨_,_,h⟩ := Result.bind_ok h
    obtain ⟨_,_,h⟩ := Result.bind_ok h
    split at h <;> cases h <;> exact first

theorem staging (start : Locals p) (h : Syntax.appendCall p line name args = .ok q) : Locals q := by
  unfold Syntax.appendCall at h
  simp only [pure_bind] at h
  split at h <;> split at h
  all_goals first | exact stage start h | cases h; exact start

theorem supplied (start : Locals p) (h : Syntax.appendSupplied p line c = .ok q) : Locals q := by
  unfold Syntax.appendSupplied at h
  dsimp only at h
  split at h
  · exact stage start h
  · obtain ⟨_,_,h⟩ := Result.bind_ok h
    cases h; exact start

end ViveProofs.CoreSyntax.StorageOp.Authored
