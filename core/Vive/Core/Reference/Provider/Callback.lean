-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Host
import Vive.Core.Reference.Provider.Ownership
import Vive.Core.Disposal.Specialization

namespace Vive.Core.Reference.Provider
open FrameOccupancy.Composition hiding host

/-- The first argument is supplied by the suspended driver. The host
    supplies the other inputs only for this invocation. -/
def callbackArgs (driver tail : Slots) := #[driver[0]!] ++ tail

private theorem Incoming.update {now : Slots} (h : Incoming records d entry now)
    (atSlot : d.args[0]? = some s) (live : s.live = true)
    (shape : ∃ v, value = some v ∧ stored records s.ty v)
    (same : loan s = true → value = now[0]!) :
    Incoming records d entry (now.set! 0 value) := by
  have bound : 0 < now.size := by rw [h.typed.arity]; exact (List.getElem?_eq_some_iff.mp atSlot).1
  have here : (now.set! 0 value)[0]! = value := by rw [CallInventory.value_eq_join]; simp [bound]
  have there {i : Nat} (ne : i ≠ 0) : (now.set! 0 value)[i]! = now[i]! := by
    simp [CallInventory.value_eq_join,Ne.symm ne]
  constructor
  · constructor
    · simpa using h.typed.arity
    · intro i a decl
      rw [← CallInventory.value_eq_join]
      by_cases zero : i = 0
      · subst i
        cases Option.some.inj (atSlot.symm.trans decl)
        obtain ⟨_,v,_⟩ := shape
        rw [here,live,v]; rfl
      · rw [there zero,CallInventory.value_eq_join]
        exact h.typed.present i a decl
    · intro i a decl entered byte
      by_cases zero : i = 0
      · subst i
        cases Option.some.inj (atSlot.symm.trans decl)
        rw [here,same (by simp [loan,byte])]
        exact h.typed.views _ _ atSlot live byte
      · rw [there zero]
        exact h.typed.views i a decl entered byte
    · intro i a decl entered
      by_cases zero : i = 0
      · subst i
        cases Option.some.inj (atSlot.symm.trans decl)
        rw [here]
        exact shape
      · rw [there zero]
        exact h.typed.stored i a decl entered
  · intro i a decl bound
    by_cases zero : i = 0
    · subst i
      cases Option.some.inj (atSlot.symm.trans decl)
      rw [here,same bound]
      exact h.loans _ _ atSlot bound
    · rw [there zero]
      exact h.loans i a decl bound

/-- The source and the stack frame name the same views on entry and
    after either ordinary return. Stores affect the borrowed storage. -/
def CapturedLoans (d : Proc) (original current : Slots) : Prop :=
  ∀ {i slot}, i < d.callbackPrefix → d.args[i]? = some slot →
    slot.ty.isLoanDescriptor = true → current[i]! = original[i]!

/-- The ordinary ABI checks for a concrete callback. A handle must
    either retain its original borrowed receiver or return the edited
    nominal receiver. -/
theorem Incoming.callback {target : Proc} {now : Slots} (h : Incoming records d entry now)
    (checked : Foreign.checkCallback d target [] records = .ok ())
    (unanchored : target.args[0]!.origins = none)
    (kept : CapturedLoans d now slots)
    (done : Outputs records target (callbackArgs now tail) ok slots) :
    Incoming records d entry (now.set! 0 slots[0]!) := by
  obtain ⟨self,ctx,recv,slot,ty,kind,held,retained⟩ := Foreign.callback_context checked
  simp only [List.zip_nil_right,Disposal.subst_empty] at ty
  have root : self.origins = none := by simpa [recv] using unanchored
  have value := done.formal recv
  simp only [result,retained.onExit,if_true] at value
  apply h.update slot held.1
  · rw [ty]
    exact done.stored recv (retained.onExit ok)
  · intro borrowed
    simp only [Proc.acceptsReceiver, Bool.or_eq_true, Bool.and_eq_true] at kind
    rcases kind with nominal | ⟨captured, view⟩
    · cases kind' : self.ty <;> simp [ty,kind'] at nominal
      all_goals simp [loan,ty,kind',Ty.isByteView] at borrowed
      simp only [occupied,kind',Slot.exactRoot?,root,Option.bind_none,retained.1,if_true] at value
      simpa [callbackArgs,Array.getElem?_append,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using value.1
    · have explicit : d.callbackPrefix ≠ 0 := by simpa [Proc.callbackLoans] using captured
      exact kept (Nat.pos_of_ne_zero explicit) slot view

/-- A callback supplies only the outputs selected by its actual status.
    Its first argument is a retained context, never a staged output. -/
theorem callback_outputs (checked : Foreign.checkCallback d target [] records = .ok ())
    (done : Outputs records target input ok returnedSlots)
    (published : (s,i) ∈ Foreign.exitWrites target (vacantParams target.args.zipIdx) ok) :
    i ≠ 0 ∧ ∃ v, returnedSlots[i]! = some v := by
  obtain ⟨recv,_,found,_,_,_,_,kept⟩ := Foreign.callback_context checked
  obtain ⟨slot,vacant,promised⟩ := Foreign.mem_exitWrites.mp published
  constructor
  · rintro rfl
    cases Option.some.inj (found.symm.trans slot)
    rw [kept.1] at vacant
    contradiction
  · apply Option.isSome_iff_exists.mp
    rw [CallInventory.value_eq_join,done.returned.present i s slot]
    simpa [Proc.liveOnExit] using promised

structure Callback (p : Checked) (driver : Proc) (handler : CheckedProc) : Prop where
  target : driver.callback = some (handler.decl.name,[])
  found : p.findProc? handler.decl.name = some handler
  checked : Foreign.checkCallback driver handler.decl [] p.records = .ok ()
  plain : handler.decl.args[0]!.origins = none

/-- An ordinary driver may call its handler zero or more times, interleaving
    its own permitted writes. The handler is a real Reference execution
    with its own provider environment. A fault cannot produce an ordinary
    callback return or resume the driver. -/
inductive Invocations (p : Checked) (policy : RunPolicy) (oracle : Oracle σ)
    (d : Proc) (handler : CheckedProc) :
    Slots → Memory → σ → List Bool → Slots → Memory → σ → Prop where
  | finish (edits : Edits d args m n) :
      Invocations p policy oracle d handler args m driverState [] args n final
  | call (edits : Edits d args m start)
      (loans : CapturedLoans d args (callbackArgs args tail) ∧ CapturedLoans d args slots)
      (supplied : Inputs p.records handler.decl (callbackArgs args tail))
      (ran : Execution p policy oracle (Machine.frame handler (callbackArgs args tail)) []
        start host (.returned ok slots) after next)
      (more : Invocations p policy oracle d handler (args.set! 0 slots[0]!) after next rest last mem final) :
      Invocations p policy oracle d handler args m driverState (ok :: rest) last mem final

/-- A handler proof from a closed or previously proved environment. -/
def Responds (p : Checked) (policy : RunPolicy) (oracle : Oracle σ) (handler : CheckedProc) : Prop :=
  ∀ args m driverState ok slots mem final, Inputs p.records handler.decl args →
    Execution p policy oracle (Machine.frame handler args) [] m driverState (.returned ok slots) mem final →
    Outputs p.records handler.decl args ok slots

theorem Invocations.typed (calls : Invocations p policy oracle d handler args m driverState trace last mem final)
    (abi : Callback p d handler) (valid : Responds p policy oracle handler)
    (initial : Incoming p.records d entry args) : Incoming p.records d entry last := by
  induction calls with
  | finish => exact initial
  | call _ loans supplied ran _ ih =>
    exact ih (initial.callback abi.checked abi.plain loans.2 (valid _ _ _ _ _ _ _ supplied ran))

/-- Callback edits propagate even when the driver ultimately refuses.
    Its hidden output staging cannot change any other argument. -/
theorem Invocations.supply (calls : Invocations p policy oracle d handler args m driverState trace last mem final)
    (abi : Callback p d handler) (valid : Responds p policy oracle handler)
    (driver : direct d = true) (defined : Written (stored p.records) d ok staged) :
    FrameOccupancy.Composition.Supply p.records d args ok (commit d last staged ok) := by
  intro input
  exact defined.ownership driver (calls.typed abi valid (.start input))

end Vive.Core.Reference.Provider
