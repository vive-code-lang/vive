-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Incoming.Writes

namespace Vive.Core.Native.ObjectC.Incoming
open Reference Reference.Interleaving
open Machine (Scope Kind Cells writesSlot)
variable {ctx : Scope} {f : Addresses} {m : Memory} {s : Slots} {c : Cells} {op : Core.Op}

/-- The ordinary operations interleaved with selections from
    protected caller slices. Object stores use their declared
    element layout and only their own view's writable extent. -/
def Allowed (ctx : Scope) (p : Checked) (q : CheckedProc) : Core.Op → Prop
  | .set d _ | .bin _ d .. => ctx.kind d = .number Machine.wide
  | .cmp .. | .clear .. | .endLoans .. => True
  | .drop d => d < ctx.vars.length
  | .object (.write dst _ src shape) => WriteShape ctx p q dst src shape
  | .object (.view dst src _ _ l) => WindowShape ctx dst src l
  | _ => False

instance : Decidable (Allowed ctx p q op) := by unfold Allowed; split <;> infer_instance

theorem Ready.ordinary (st : State ctx f base m s c) (ok : Allowed ctx p q op)
    (physical : Typed.Active p root notes policy q init pc s) (ran : runOp policy s m op = .ok out)
    (change : Machine.Change c (writesSlot op) none vals) :
    Ready ctx f base out.mem out.slots vals ∧ Confined (other f) m out.mem := by
  unfold Allowed at ok
  split at ok <;> try contradiction
  · obtain ⟨_,_,last⟩ := Result.bind_ok ran
    cases last
    exact ⟨Ready.put st.ready (carries change) (by rw [ok]; trivial),.refl⟩
  · obtain ⟨_,_,more⟩ := Result.bind_ok ran
    obtain ⟨_,_,last⟩ := Result.bind_ok more
    cases last
    exact ⟨Ready.put st.ready (carries change) (by rw [ok]; trivial),.refl⟩
  · rw [constant change]
    obtain ⟨_,_,more⟩ := Result.bind_ok ran
    obtain ⟨_,_,last⟩ := Result.bind_ok more
    cases last
    exact ⟨st.ready,.refl⟩
  · rw [constant change]
    cases ran
    exact ⟨Ready.clear st.ready _,.refl⟩
  · rw [constant change]
    cases ran
    exact ⟨Ready.retire st.ready _,.refl⟩
  · rw [constant change]
    obtain ⟨_,read,last⟩ := Result.bind_ok ran
    cases last
    dsimp only
    rw [st.store.release ok read]
    exact ⟨Ready.clear st.ready _,.refl⟩
  · exact Ready.store st.ready ok physical ran (carries change)
  · exact Ready.window st.ready ok ran (carries change)

end Vive.Core.Native.ObjectC.Incoming
