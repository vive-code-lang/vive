-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Instructions
import Vive.Core.ByteInputsProof
import Vive.Core.Reference.Provider.Scheduled
import Vive.Core.Reference.FrameOccupancy.Facts

namespace Vive.Core.Reference.Interleaving.Schedule

private theorem additional_kept (ran : runOp policy s m op = .ok out) (away : preserves.additional i op) :
    out.slots[i]? = s[i]? := by
  cases op <;> try contradiction
  all_goals dsimp only [preserves.additional] at away
  case host h =>
    obtain ⟨⟨_,value⟩,_,done⟩ := Result.bind_ok ran
    dsimp only at done
    cases dst : h.destination <;> cases value <;> simp only [dst] at done <;> cases done <;> try rfl
    simp only [dst,bne_iff_ne,ne_eq,Option.some.injEq] at away
    simp [Array.set!_eq_setIfInBounds,away]
  all_goals
    simp only [Bool.and_eq_true,bne_iff_ne] at away
    apply (show Result.Ensures (fun e : Effect => e.slots[i]? = s[i]?) _ → _ from by
      intro h; unfold Result.Ensures at h; exact h _ ran)
    simp only [runOp]
    repeat' first
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
      | rfl
      | solve | simp [Array.set!_eq_setIfInBounds,away]
      | split

theorem preserved (known : stable p q ins) (held : descriptor q i = true) :
    preserves p q.decl i ins = true := by
  cases slot : q.decl.args[i]? with
  | none => simp [descriptor,slot] at held
  | some s =>
    have kept := List.all_eq_true.mp known (s,i) (List.mem_zipIdx_iff_getElem?.mpr slot)
    simp only [descriptor,slot,Option.any_some] at held
    simpa [held] using kept

theorem primitive_kept (held : preserves p d i (.step op y n) = true)
    (ran : runOp policy s m op = .ok out) : out.slots[i]? = s[i]? := by
  have ordinary {op} (ran : runOp policy s m op = .ok out)
      (cover : (Range.preservesSlot i op || preserves.additional i op) = true) :
      out.slots[i]? = s[i]? :=
    (Bool.or_eq_true_iff.mp cover).elim (Range.preservesSlot_sound ran) (additional_kept ran)
  cases op
  case borrowCell =>
    rcases FrameOccupancy.Composition.resident_read ran with stayed | ⟨_,_,_,_,_,_,written⟩
    · rw [stayed.2]
    · simp [written,Array.set!_eq_setIfInBounds,bne_iff_ne.mp held]
  case borrow =>
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    cases done
    simp [Array.set!_eq_setIfInBounds,bne_iff_ne.mp held]
  case init =>
    obtain ⟨n,_,done⟩ := Result.bind_ok ran
    cases take : Reference.request policy m n.toNat with
    | mk ok mem =>
      cases ok <;> simp [take,pure,Except.pure,bind,Except.bind] at done <;> cases done
      · rfl
      · simp [Array.set!_eq_setIfInBounds,bne_iff_ne.mp held]
  case bank | protocol | choice | joinStart | call => cases ran <;> rfl
  case lend | restore => exact Range.preservesSlot_sound ran (by simpa [Range.preservesSlot,Range.writtenSlots,preserves,ne_comm] using held)
  all_goals exact ordinary ran held

theorem scheduled_kept (held : preserves p d i (.step op y n))
    (effect : Provider.Observed d op s ok t) : t[i]? = s[i]? := by
  cases effect <;> try rfl
  case cleared =>
    dsimp only [preserves] at held
    have outside : i ∉ Provider.cleanup d := by simpa using held
    generalize Provider.cleanup d = ids at outside ⊢
    induction ids generalizing s with
    | nil => rfl
    | cons j rest ih =>
      simp only [List.mem_cons,not_or] at outside
      change (moveArgs (s.set! j none) rest)[i]? = _
      rw [ih outside.2, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm outside.1)]
  all_goals rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (bne_iff_ne.mp held)]

theorem descriptor_kept (cover : ∀ proc ∈ p.procs, proc.code.all (stable p proc) = true)
    (present : q ∈ p.procs) (held : descriptor q i = true)
    (path : History p policy q start pc slots) : slots[i]? = start[i]? := by
  have kept {f j} {pc : Nat} {ins : Instr} (ok : f ∈ p.procs ∧ descriptor f j = true) (atPC : f.code[pc]? = some ins) :
      preserves p f.decl j ins = true := by
    obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp atPC
    exact preserved (Array.all_eq_true.mp (cover f ok.1) _ inside) ok.2
  apply ByteInputs.history_slot (fun f j => f ∈ p.procs ∧ descriptor f j = true) _ _ path i ⟨present,held⟩
  · intro _ _ _ _ _ _ _ _ _ ok site ran
    exact primitive_kept (kept ok site) ran
  · intro _ pos _ name _ _ _ _ _ k _ ok site pair found
    have check := List.all_eq_true.mp (kept ok site) (pos,k) pair
    exact ⟨List.mem_of_find?_eq_some found,by simpa [Checked.findProc?_eq,found] using check⟩

end Vive.Core.Reference.Interleaving.Schedule
