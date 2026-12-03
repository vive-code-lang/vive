-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Simple
import Vive.Core.ScalarForwarding

/-! A primitive can replace a physical register only in an operand role that
    mutates the frame. Writing a byte edits the backing region. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing

def mutates (op : Op) : IR.Role → Bool
  | .take | .clear | .write => true
  | .update => !(op matches .byteStore .. | .object (.write ..))
  | _ => false

def Avoids (i : Nat) (op : Op) :=
  ∀ x ∈ (operands op).1, mutates op x.1 → x.2 ≠ i

private theorem missing {ids : List Nat} (ok : ∀ j ∈ ids, j ≠ i) : i ∉ ids := fun h => ok i h rfl

private theorem immutable (ran : runOp policy s m (.returnOctets v src false) = .ok out) : out.slots = s := by
  obtain ⟨⟨value,_⟩,read,done⟩ := Result.bind_ok ran
  cases done
  obtain ⟨view,_,more⟩ := Result.bind_ok read
  obtain ⟨val,held,more⟩ := Result.bind_ok more
  have before := FrameOccupancy.Composition.source_slot held
  simp only [Bool.not_false,↓reduceIte,pure_bind] at more
  split at more
  all_goals
    first | obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok more; cases done | cases more
    change s.set! src (some value) = s
    rw [← before,Array.set!_eq_setIfInBounds,getElem!_pos s src (Ownership.inFrame before)]
    simp [Array.setIfInBounds,Ownership.inFrame before]

theorem physical (i : Nat) (free : Avoids i op) (ran : runOp policy s m op = .ok out) :
    out.slots[i]? = s[i]? := by
  cases op <;> try contradiction
  case' destination op | object op | host op => cases op
  case' borrow _ _ p => obtain ⟨b,fs⟩ := p; cases b
  case' caseOf _ _ _ borrow => cases borrow
  case' returnOctets _ _ edit =>
    cases edit <;> try rw [immutable ran]
  case' scalar _ expr => cases expr
  case' openWindow w => obtain ⟨d,src,x,n,series⟩ := w; cases series
  all_goals
    unfold Avoids at free
    operand_facts at free
    try simp [mutates,Option.mapM,StateT.run_bind,StateT.run_pure,recordArg_run] at free
    try solve
      | apply ScalarInputs.primitive_keeps ran
        simp [ScalarInputs.primitiveKeeps,ScalarInputs.written,Range.writtenSlots,Range.destinationWrites,
          ObjectOp.destination,HostView.Operation.destination]
        all_goals
          first
          | omega
          | exact missing free
          | exact ⟨Ne.symm free.2,missing free.1⟩
          | exact ⟨Ne.symm free.1,missing free.2⟩
          | exact Ne.symm (free .write _ (.inr ⟨rfl,rfl⟩) rfl)
          | simp [SlotUse.disjoint,Operation.foldOperands,Operation.traverse] <;> omega
  all_goals
    simp only [runOp,objectOp] at ran
    repeat' first
      | obtain ⟨_,_,ran⟩ := Result.bind_ok ran
      | solve | cases ran <;> simp [Array.set!_eq_setIfInBounds,free]
      | split at ran
      | dsimp only at ran


theorem assigned (xs : List (Nat × α)) (outside : ∀ p ∈ xs, p.1 ≠ i) (f : Array α) :
    (xs.foldl (fun a p => a.setIfInBounds p.1 p.2) f)[i]? = f[i]? := by
  induction xs generalizing f with
  | nil => rfl
  | cons p xs ih =>
    rw [List.foldl_cons,ih (fun x hit => outside _ (.tail _ hit))]
    exact Array.getElem?_setIfInBounds_ne (outside p (.head _))

theorem context_kept (i : Nat) (free : Avoids i op) (ran : runOp policy s m op = .ok out) :
    (result g f op ok)[i]? = f[i]? := by
  apply assigned
  unfold updates
  split <;> try contradiction
  · simp
  split
  · simp
  intro pair hit
  obtain ⟨⟨role,j⟩,mem,source⟩ := List.mem_filterMap.mp hit
  cases role <;> cases source <;> exact free _ mem rfl

theorem unretired (outside : i ∉ returnedWindows g) : (retire g f op)[i]? = f[i]? := by
  have all_ (xs : List Nat) (free : i ∉ xs) (base : Frame) :
      (xs.foldl (fun a j => a.setIfInBounds j (promote f (endingSlots op) j)) base)[i]? = base[i]? := by
    induction xs generalizing base with
    | nil => rfl
    | cons j js ih =>
      simp only [List.mem_cons,not_or] at free
      rw [List.foldl_cons,ih free.2]
      exact Array.getElem?_setIfInBounds_ne (Ne.symm free.1)
  unfold retire
  dsimp only
  split
  · rfl
  · exact all_ _ outside f

theorem retire_kept {g : Env} (none_ : (g.slot i).origins = none) : (retire g f op)[i]? = f[i]? :=
  unretired (by simp [returnedWindows,none_])

end Vive.Core.Reference.Typed.Loans
