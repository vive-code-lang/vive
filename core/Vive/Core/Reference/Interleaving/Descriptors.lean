-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteInputsProof
import Vive.Core.Reference.Provider.Scheduled
import Vive.Core.Reference.FrameOccupancy.Facts

namespace Vive.Core.Reference.Interleaving.Schedule

/-- Typed views, byte and word spans are caller-owned descriptors. Transactions can
    write their backing storage, but do not replace the descriptors. -/
def descriptor (q : CheckedProc) (i : Nat) :=
  q.decl.args[i]?.any fun slot => slot.live && (slot.ty.isMemoryView || slot.ty.isTypedView)

private def additional (i : Nat) : Op → Bool
  | .host h => h.destination != some i
  | .boolEq .. => true
  | .openSlice d .. | .capacity d .. | .releaseEmpty d | .sinit d .. => d != i
  | .cellNew d s | .cellTake d s | .exchangeField d _ _ s
  | .compactClose d s | .compactNext d s | .compactNextBack d s | .compactKeep d s => d != i && s != i
  | _ => false

private theorem additional_kept (ran : runOp policy s m op = .ok out) (away : additional i op) :
    out.slots[i]? = s[i]? := by
  cases op <;> try contradiction
  case host h =>
    obtain ⟨⟨_,value⟩,_,done⟩ := Result.bind_ok ran
    dsimp only at done
    cases dst : h.destination <;> cases value <;> simp only [dst] at done <;> cases done <;> try rfl
    simp only [additional,dst,bne_iff_ne,ne_eq,Option.some.injEq] at away
    simp [Array.set!_eq_setIfInBounds,away]
  all_goals
    simp only [additional,Bool.and_eq_true,bne_iff_ne] at away
    apply (show Result.Ensures (fun e : Effect => e.slots[i]? = s[i]?) _ → _ from by
      intro h; unfold Result.Ensures at h; exact h _ ran)
    simp only [runOp]
    repeat' first
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
      | rfl
      | solve | simp [Array.set!_eq_setIfInBounds,away]
      | split

def preserves (p : Checked) (d : Proc) (i : Nat) : Instr → Bool
  | .step (.bank .cleanup) .. => !(Provider.cleanup d).contains i
  | .step (.bank (.save ..)) .. => true
  | .step (.bank (.restore j ..)) .. | .step (.bank (.views j ..)) .. |
    .step (.bank (.copy j ..)) .. | .step (.protocol (.recvWord _ j)) .. => j != i
  | .step (.protocol _) .. | .step .choice .. | .step .joinStart .. => true
  | .step (.call name _ xs _) .. =>
    xs.zipIdx.all fun (j,k) => j != i || (p.findProc? name).any fun child => descriptor child k
  | .step (.object (.write ..)) .. => true
  | .step (.borrowCell dst ..) .. | .step (.borrow dst ..) .. | .step (.init dst _) .. => dst != i
  | .step op .. => Range.preservesSlot i op || additional i op
  | _ => true

def stable (p : Checked) (q : CheckedProc) (ins : Instr) :=
  (List.range q.decl.args.length).all fun i => !descriptor q i || preserves p q.decl i ins

theorem preserved (known : stable p q ins) (held : descriptor q i = true) :
    preserves p q.decl i ins = true := by
  have inside : i < q.decl.args.length := by
    by_cases h : i < q.decl.args.length
    · exact h
    · simp [descriptor,List.getElem?_eq_none (Nat.le_of_not_gt h)] at held
  simpa [held] using List.all_eq_true.mp known i (List.mem_range.mpr inside)

theorem primitive_kept (held : preserves p d i (.step op y n) = true)
    (ran : runOp policy s m op = .ok out) : out.slots[i]? = s[i]? := by
  unfold preserves at held
  split at held <;> rename_i eq <;> try { cases eq; cases ran <;> rfl }
  · cases eq
    obtain ⟨_,_,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done
    · cases done; rfl
    simp only [pure_bind] at done
    obtain ⟨_,_,last⟩ := Result.bind_ok done
    cases last; rfl
  · cases eq
    rcases FrameOccupancy.Composition.resident_read ran with stayed | ⟨_,_,_,_,_,_,written⟩
    · rw [stayed.2]
    · simp [written,Array.set!_eq_setIfInBounds,bne_iff_ne.mp held]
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
    rcases Bool.or_eq_true_iff.mp held with ordinary | extra
    · obtain ⟨changed,known,away⟩ := Range.preservesSlot_on_edge ordinary out.ok
      exact Range.reference_writes ran known i away
    · exact additional_kept ran extra
  · exact (eq op y n rfl).elim

theorem scheduled_kept (held : preserves p d i (.step op y n))
    (effect : Provider.Observed d op s ok t) : t[i]? = s[i]? := by
  cases effect <;> try rfl
  case cleared =>
    have outside : i ∉ Provider.cleanup d := by simpa [preserves] using held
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
