-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.Budget.Execution
import ViveProofs.HostEntry

namespace ViveProofs.HostEntry.Budget
open Vive.Core Reference

theorem prepared (init : Prepared p name graph q) (done : runHostObserved p name xs n policy = .ok out) :
    ∃ k, Exact (fun n => runHostObserved p name xs n policy) (exhausted graph) out k := by
  obtain ⟨r,bs⟩ := out
  obtain ⟨args,m,stop,final,inputs,run,out⟩ := init.invokes.mp done
  obtain ⟨k,h⟩ := callable run
  refine ⟨k,h.transport ?_ ?_⟩
  · exact fun _ ok => init.invokes.mpr ⟨args,m,stop,final,inputs,ok,out⟩
  · exact fun _ err => init.diagnostic inputs err

/-- Exact cost in public Reference instructions. Successful
    preparation identifies which runner issues the diagnostic. -/
def Cost (compiled : Result Checked) (name : String) (xs : List HostInput) (policy : RunPolicy)
    (out : RunReport × Array ByteArray) (first : Nat) : Prop :=
  ∃ p graph q, compiled = .ok p ∧ Prepared p name graph q ∧
    Exact (fun n => runHostObserved p name xs n policy) (exhausted graph) out first

theorem Cost.unique (a : Cost compiled name xs policy r n) (b : Cost compiled name xs policy r' n') :
    n = n' ∧ r = r' := by
  obtain ⟨p,_,_,eq,_,a⟩ := a
  obtain ⟨q,_,_,eq',_,b⟩ := b
  cases Except.ok.inj (eq.symm.trans eq')
  exact a.unique b

theorem Cost.iff (bound : Cost compiled name xs policy r n) :
    (compiled >>= fun g => runHostObserved g name xs k policy) = .ok r ↔ n ≤ k := by
  obtain ⟨p,_,_,rfl,_,h⟩ := bound
  exact h.iff

theorem cost_iff :
    (∃ k, (compiled >>= fun g => runHostObserved g name xs k policy) = .ok out) ↔ ∃ n, Cost compiled name xs policy out n := by
  constructor
  · rintro ⟨k,run⟩
    obtain ⟨p,built,done⟩ := Result.bind_ok run
    obtain ⟨_,prep,_⟩ := Result.bind_ok done
    have init := Prepared.checked prep
    obtain ⟨n,ok⟩ := prepared init done
    exact ⟨n,p,_,_,built,init,ok⟩
  · exact fun ⟨n,h⟩ => ⟨n,h.iff.mpr (Nat.le_refl n)⟩

end ViveProofs.HostEntry.Budget
