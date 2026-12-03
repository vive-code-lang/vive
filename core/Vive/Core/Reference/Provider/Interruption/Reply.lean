-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Interruption.Caller
import Vive.Core.Reference.Provider.Invocation

/-!
# Interruptions in the continuation of a prepared call

After a completed local or native invocation the interrupted suffix
starts with the actual reply and host state. For a native request
the only other possible interruption is absence of an oracle reply.
-/
namespace Vive.Core.Reference.Provider

open Machine
open ParallelReturn (resumeCaller withCaller unwind)

variable {p : Checked} {policy : RunPolicy} {oracle : Oracle σ}

private theorem resumes (run : Execution p policy oracle f ks m h result b c) (eq : result = .returned ok slots)
    (rest : Interrupted p policy oracle (resumeCaller saved ok slots) tail b c cause n k) :
    Interrupted p policy oracle f (ks ++ saved :: tail) m h cause n k := by
  induction run with
  | stop first => cases eq; exact .next (first.under saved tail) rest
  | next first _ ih => exact .next (first.under saved tail) (ih eq rest)

theorem Interrupted.resumed (run : Execution p policy oracle f ks m h (.returned ok slots) b c)
    (rest : Interrupted p policy oracle (resumeCaller saved ok slots) tail b c cause n k) :
    Interrupted p policy oracle f (ks ++ saved :: tail) m h cause n k :=
  resumes run rfl rest

variable {f : Frame} {q : CheckedProc}

theorem Blocked.native_iff
    (fetch : f.proc.code[f.pc]? = some (.step (.call name tys args ws) y z))
    (prep : prepareCall f.slots args ws = .ok (some (actual,parents)))
    (found : findProc p name = .ok q) (leaf : q.decl.nativeLeaf = some fn) :
    Blocked p policy oracle f ks m h ↔ ∀ out k, ¬ oracle fn actual m h out k := by
  constructor
  · intro wait out k reply
    exact wait (.foreign (.dispatch fetch prep found leaf reply))
  · intro none_ _ _ step
    obtain ⟨out,reply,_⟩ := (Step.native_iff fetch prep found leaf).mp step
    exact none_ out _ reply

theorem Interrupts.native (run : Interrupts p policy oracle fuel f ks m h cause n k)
    (fetch : f.proc.code[f.pc]? = some (.step (.call name tys args ws) y z))
    (prep : prepareCall f.slots args ws = .ok (some (actual,parents)))
    (found : findProc p name = .ok q) (leaf : q.decl.nativeLeaf = some fn) :
    ((∀ out next, ¬ oracle fn actual m h out next) ∧ cause = .blocked ∧ n = m ∧ k = h) ∨
      ∃ out next j, oracle fn actual m h out next ∧ j < fuel ∧
        Interrupts p policy oracle j (resume f args parents y z out) ks out.mem next cause n k := by
  cases run with
  | blocked at_ => exact .inl ⟨(Blocked.native_iff fetch prep found leaf).mp at_,rfl,rfl,rfl⟩
  | fault stop =>
    obtain ⟨_,_,eq⟩ := (Step.native_iff fetch prep found leaf).mp stop
    cases eq
  | next first later =>
    obtain ⟨out,reply,eq⟩ := (Step.native_iff fetch prep found leaf).mp first
    cases eq
    exact .inr ⟨out,_,_,reply,by omega,later⟩

theorem Interrupts.wait (run : Interrupts p policy oracle fuel f ks m h cause n k) (no : Blocked p policy oracle f ks m h) :
    cause = .blocked ∧ n = m ∧ k = h := by
  cases run with
  | blocked => exact ⟨rfl,rfl,rfl⟩
  | fault first => exact (no first).elim
  | next first _ => exact (no first).elim

end Vive.Core.Reference.Provider
