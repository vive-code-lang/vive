-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteInputsProof

namespace Vive.Core.Reference.Interleaving.Schedule

/-- Byte and word spans are caller-owned descriptors. Transactions can
    write their backing storage, but do not replace the descriptors. -/
def descriptor (q : CheckedProc) (i : Nat) :=
  q.decl.args[i]?.any fun slot => slot.live && slot.ty.isMemoryView

def preserves (p : Checked) (i : Nat) : Instr → Bool
  | .step (.protocol (.recvWord _ j)) .. => j != i
  | .step (.protocol _) .. | .step .choice .. | .step .joinStart .. => true
  | .step (.call name _ xs _) .. =>
    xs.zipIdx.all fun (j,k) => j != i || (p.findProc? name).any fun child => descriptor child k
  | .step (.borrow dst ..) .. | .step (.init dst _) .. => dst != i
  | .step op .. => Range.preservesSlot i op
  | _ => true

def stable (p : Checked) (q : CheckedProc) (ins : Instr) :=
  (List.range q.decl.args.length).all fun i => !descriptor q i || preserves p i ins

theorem preserved (known : stable p q ins) (held : descriptor q i = true) :
    preserves p i ins = true := by
  have inside : i < q.decl.args.length := by
    by_cases h : i < q.decl.args.length
    · exact h
    · simp [descriptor,List.getElem?_eq_none (Nat.le_of_not_gt h)] at held
  simpa [held] using List.all_eq_true.mp known i (List.mem_range.mpr inside)

theorem primitive_kept (held : preserves p i (.step op y n) = true)
    (ran : runOp policy s m op = .ok out) : out.slots[i]? = s[i]? := by
  unfold preserves at held
  split at held <;> rename_i eq
  · cases eq; cases ran
  · cases eq; cases ran
  · cases eq; cases ran
  · cases eq; cases ran; rfl
  · cases eq; cases ran
  · cases eq
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    cases done
    simp [Array.set!_eq_setIfInBounds,bne_iff_ne.mp held]
  · cases eq
    obtain ⟨n,_,done⟩ := Result.bind_ok ran
    cases take : Reference.request policy m n.toNat with
    | mk ok mem =>
      cases ok <;> simp [take,pure,Except.pure,bind,Except.bind] at done <;> cases done
      · rfl
      · simp [Array.set!_eq_setIfInBounds,bne_iff_ne.mp held]
  · cases eq
    obtain ⟨changed,known,away⟩ := Range.preservesSlot_on_edge held out.ok
    exact Range.reference_writes ran known i away
  · exact (eq op y n rfl).elim

theorem descriptor_kept (cover : ∀ proc ∈ p.procs, proc.code.all (stable p proc) = true)
    (present : q ∈ p.procs) (held : descriptor q i = true)
    (path : History p policy q start pc slots) : slots[i]? = start[i]? := by
  have kept {f j} {pc : Nat} {ins : Instr} (ok : f ∈ p.procs ∧ descriptor f j = true) (atPC : f.code[pc]? = some ins) :
      preserves p j ins = true := by
    obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp atPC
    exact preserved (Array.all_eq_true.mp (cover f ok.1) _ inside) ok.2
  apply ByteInputs.history_slot (fun f j => f ∈ p.procs ∧ descriptor f j = true) _ _ path i ⟨present,held⟩
  · intro _ _ _ _ _ _ _ _ _ ok site ran
    exact primitive_kept (kept ok site) ran
  · intro _ pos _ name _ _ _ _ _ k _ ok site pair found
    have check := List.all_eq_true.mp (kept ok site) (pos,k) pair
    exact ⟨List.mem_of_find?_eq_some found,by simpa [Checked.findProc?_eq,found] using check⟩

end Vive.Core.Reference.Interleaving.Schedule
