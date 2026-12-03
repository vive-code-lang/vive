-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Synchronous.Outcome

/-! Replay either form of completion at every sufficiently
    large fuel. An ordinary return continues to satisfy the
    original provider semantics; a callback fault stops
    at its issuing instruction. -/
namespace Vive.Core.Reference.Provider.Synchronous

open Machine
variable {s : Service σ}

def Eventually (s : Service σ) (p : Checked) (policy : RunPolicy) (f : Frame) (ks : List Continuation) (m : Memory)
    (h : σ) (stop : Stop) (mem : Memory) (k : σ) :=
  ∃ fuel, ∀ t, fuel ≤ t → s.run p policy t f ks m h = .ok (stop,mem,k)

theorem Eventually.matched (ended : s.advance p policy f ks m h = .ok (.stop stop mem,k)) :
    Eventually s p policy f ks m h stop mem k := by
  refine ⟨1,?_⟩
  rintro (_|n) bound
  · omega
  rw [Service.run,ended]; rfl

theorem Eventually.before (next : s.advance p policy f ks m h = .ok (.next g tail after,a))
    (rest : Eventually s p policy g tail after a stop mem k) : Eventually s p policy f ks m h stop mem k := by
  obtain ⟨fuel,fit⟩ := rest
  refine ⟨fuel+1,?_⟩
  rintro (_|n) bound
  · omega
  rw [Service.run,next]
  exact fit n (by omega)

variable (same : s.ordinary.coherent)
include same

theorem regular (exec : Execution p policy s.ordinary.oracle f ks m h stop mem k) :
    Eventually s p policy f ks m h stop mem k := by
  induction exec with
  | stop end_ => exact .matched (Service.step same end_)
  | next step _ ih => exact ih.before (Service.step same step)

theorem Raised.replay (raised : Raised s p policy f ks m h stop mem k) :
    Eventually s p policy f ks m h stop mem k := by
  induction raised with
  | here q sent => exact .matched (Service.issued q sent)
  | before step _ ih => exact ih.before (Service.step same step)

theorem Runs.replay (path : Runs s p policy f ks m h stop mem k) :
    Eventually s p policy f ks m h stop mem k := path.elim (regular same) (Raised.replay same)

theorem iff_run : Runs s p policy f ks m h stop mem k ↔
    ∃ t, s.run p policy t f ks m h = .ok (stop,mem,k) := by
  constructor
  · intro h; obtain ⟨t,get⟩ := h.replay same; exact ⟨t,get _ (Nat.le_refl _)⟩
  · rintro ⟨_,ok⟩; exact Service.sound ok

end Vive.Core.Reference.Provider.Synchronous
