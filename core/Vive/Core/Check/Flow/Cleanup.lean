-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Access

/-! A bank cleanup releases the word and owner slots outside the
    retained inputs. Its producer checks every release for loans. -/
namespace Vive.Core.Check.Flow.Cleanup

open Result
open Typing (cleanSlot applyChanges)

private def writes (g : Typing.Env) (ids : List Nat) := (ids.filter (cleanSlot g)).map (·,SlotState.vacant)

variable {held : Nat → Bool}

private theorem scanned {step : Slot × Nat → Live → Result (ForInStep Live)} {xs : List (Slot × Nat)}
    (ran : forIn xs s step = .ok next)
    (each : ∀ p ∈ xs, ∀ row act, step p row = .ok act →
      act = .yield (if cleanSlot g p.2 then mark row p.2 false else row) ∧ (cleanSlot g p.2 → held p.2 = false)) :
    next = applyChanges s (writes g (xs.map Prod.snd)) ∧ ∀ i ∈ xs.map Prod.snd, cleanSlot g i → held i = false := by
  induction xs generalizing s with
  | nil => exact ⟨(Except.ok.inj ran).symm,by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨act,first,rest⟩ := bind_ok ran
    obtain ⟨rfl,valid⟩ := each _ List.mem_cons_self _ _ first
    obtain ⟨eq,more⟩ := ih rest (fun i mem => each i (List.mem_cons_of_mem _ mem))
    refine ⟨?_,List.forall_mem_cons.mpr ⟨valid,more⟩⟩
    rw [eq]
    cases pick : cleanSlot g x.2 <;> simp [writes,pick,mark,applyChanges]

def Aligned (d : Proc) (g : Typing.Env) := ∀ slot i, d.slots[i]? = some slot →
  (!ValueInputs.retained d i && (slot.ty == .word || slot.ty == .owner)) = cleanSlot g i

theorem success (align : Aligned c.decl g) (width : s.size = c.decl.slots.length)
    (ran : transfer c pc held s (.bank .cleanup) = .ok (a,b)) :
    (a = Typing.result g s (.bank .cleanup) true ∧ b = s) ∧
    ∀ i ∈ List.range s.size, cleanSlot g i → held i = false := by
  simp only [transfer,bind_pure] at ran
  obtain ⟨out,loop,eq⟩ := bind_ok ran
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
  have ids : c.decl.slots.zipIdx.map Prod.snd = List.range s.size := by
    rw [List.zipIdx_map_snd,width,List.range_eq_range']
  change (out = applyChanges s (writes g (List.range s.size)) ∧ s = s) ∧ _
  rw [←ids]
  have both := scanned (g:=g) (held:=held) loop
  refine And.imp (fun ok => ⟨ok,rfl⟩) id (both ?_)
  rintro ⟨slot,i⟩ mem row act hit
  simp only [align slot i (List.mem_zipIdx_iff_getElem?.mp mem)] at hit
  by_cases clean : cleanSlot g i
  · simp only [clean,if_true,requireAvailable] at hit ⊢
    split at hit
    · contradiction
    exact ⟨(Except.ok.inj hit).symm,fun _ => Bool.eq_false_iff.mpr (by assumption)⟩
  simp only [clean,Bool.false_eq_true,if_false] at hit ⊢
  exact ⟨(Except.ok.inj hit).symm,False.elim⟩

theorem reads (align : Aligned c.decl g) (width : s.size = c.decl.slots.length)
    (ran : transfer c pc (SlotState.hasLoan s) s (.bank .cleanup) = .ok out)
    (sep : Typing.Separates g s (.bank .cleanup)) : Typing.Reads g s (.bank .cleanup) := by
  refine ⟨?_,?_,sep,?_⟩
  · intro _ bad; contradiction
  · intro _ bad; contradiction
  intro i bound target
  exact AccessFacts.Free.available ((success align width ran).2 i bound target)

end Vive.Core.Check.Flow.Cleanup
