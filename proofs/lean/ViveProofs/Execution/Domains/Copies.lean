-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Storage
import ViveProofs.Execution.Domains.Views
import Vive.Core.Reference.FrameOccupancy.Copies

/-! A copied range consists of elements from the source or retained elements from the destination. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open FrameOccupancy.Composition (copyTarget CopySource base_array)
variable {g : Env}

private theorem All.extract (h : All rs t xs) : All rs t (xs.extract lo hi) := by
  intro v hit
  obtain ⟨_,_,rfl⟩ := Array.mem_extract_iff_getElem.mp hit
  exact h _ (Array.getElem_mem _)

private theorem All.append (l : All rs t xs) (r : All rs t ys) : All rs t (xs ++ ys) :=
  fun v hit => (Array.mem_append.mp hit).elim (l v) (r v)

private theorem State.materialized (h : State g s) (shape : g.ty src = .slice t) (read : readSlice s src = .ok sub) :
    All g.records t (IndexedBuffer.materialize sub) := by
  obtain ⟨_,held,done⟩ := Result.bind_ok read
  have valid := (h.read held).children
  rw [shape] at valid
  cases valid with
  | plain => contradiction
  | slice items _ =>
    cases done
    apply All.extract
    rw [base_array]
    exact items

theorem State.copies (h : State g s) (shape : Shape g op) (run : runOp policy s m op = .ok out)
    (copy : copyTarget op = some (d,src)) : Values g.records g.slots out.slots := by
  have types : ∃ t, g.ty d = .buf t ∧ ∀ a ty, src.input? t = some (a,ty) → g.ty a = ty := by
    cases op <;> cases copy
    case fillRange =>
      exact ⟨_,shape,by simp [CopySource.input?]⟩
    all_goals
      simp only [Shape] at shape
      first
      | obtain ⟨kind,ty⟩ := shape
        split at kind <;> try contradiction
        rename_i t buf
        rw [buf] at ty
        exact ⟨t,buf,fun _ _ e => by cases e; exact (Option.some.inj ty).symm⟩
      | split at shape <;> try contradiction
        rename_i t buf
        exact ⟨t,buf,by simp [CopySource.input?]⟩
  obtain ⟨t,kind,source⟩ := types
  cases op <;> cases copy
  all_goals
    obtain ⟨⟨cap,xs⟩,read,more⟩ := Result.bind_ok run
    have items := h.buffer kind read
    repeat' obtain ⟨_,read,more⟩ := Result.bind_ok more
    try dsimp only at more
    split at more <;> try (cases more; exact h.values)
    rename_i updated applied
    cases more
    apply h.values.put
    apply All.buffer _ kind
    first
    | unfold IndexedBuffer.copyWithin at applied
    | unfold IndexedBuffer.extendWithin at applied
    | unfold IndexedBuffer.fillRange at applied; dsimp only at applied
    | unfold IndexedBuffer.copyFromSlice at applied
    | unfold IndexedBuffer.appendSlice at applied
    split at applied <;> cases applied
    repeat' first | apply All.append | exact items | exact items.extract | exact h.materialized (source _ _ rfl) read
    all_goals
      intro x hx
      obtain ⟨_,rfl⟩ := Array.mem_replicate.mp hx
      rw [←source _ _ rfl]
      exact h.read read

end ViveProofs.Execution.Domains
