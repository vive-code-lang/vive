-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Motion.Values

namespace ViveProofs.Renderer.Objects.Motion
open Vive.C.Objects.Motion
open Vive.C.Objects.Machine (Vars Slots)
open Vive.C.Scalar (Place Expr)
open Vive.C.Scalar.Motion (sources Memo Need)
open Renderer.Motion (cell)
open Words (number)

variable {cache : Cache} {p q : Place} {h : Body}

private theorem assigned (v : UInt64) : (cache.write p v).lookup p = some v := by
  induction cache with
  | nil => simp [Cache.write]
  | cons row xs ih =>
    obtain ⟨x,_⟩ := row
    by_cases e : p = x
    · simp [Cache.write,e]
    · simp [Cache.write,e,List.lookup_cons,beq_eq_false_iff_ne.mpr e,ih]

private theorem preserved (ne : p ≠ q) (v : UInt64) : (cache.write p v).lookup q = cache.lookup q := by
  induction cache with
  | nil => simp [Cache.write,List.lookup_cons,beq_eq_false_iff_ne.mpr ne.symm]
  | cons row xs ih =>
    obtain ⟨x,_⟩ := row
    by_cases e : p = x
    · subst x
      simp [Cache.write,List.lookup_cons,beq_eq_false_iff_ne.mpr ne.symm]
    · simp [Cache.write,List.lookup_cons,e,ih]

/-- Initialization executes at the lexical declaration, including a
    declaration visited again on a later entry into the same loop. -/
theorem capture (m : Memo) (store : Ready h.code.worker.vars s cache before) (ok : Remembers m before next) :
    ∃ held, save ⟨h,cache⟩ s m.key m.expr = some ⟨h,held⟩ ∧ Ready h.code.worker.vars s held next := by
  have full : Supplies h.code.worker.vars s (sources m.expr) := fun p hp => store.inputs p (ok.1 hp)
  obtain ⟨v,calc_⟩ := total m.safe full
  refine ⟨cache.write m.key v,?_,fun x hx => store.inputs x (ok.2.1 hx),?_⟩
  · simp [save,Active.code,calc_,number,Vive.Core.Native.ObjectC.Machine.word_cast]
  · intro other hit
    rcases ok.2.2 other hit with rfl|⟨prev,ne⟩
    · exact ⟨full,v,assigned v,calc_⟩
    · exact moved (store.saved other prev) (fun _ _ => rfl) (preserved ne v)

end ViveProofs.Renderer.Objects.Motion
