-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Names

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

variable {α : Type} [Origin α] {src : Result α}

open Vive.Compiler.Correspondence.Tasks.History (Recorded Stamp hosted_log)
open Vive.Compiler.Correspondence.Scheduling (driven)
open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned)
open Order (Chain decisions denialKey)
open Interleaving

namespace Catalog
variable (c : Catalog src compiled root target nominal) {driver : Hosted.Driver σ}

abbrev start (xs) (mem) := boot c.original xs mem

def events (c : Catalog src compiled root target nominal) (log : List Stamp) :=
  named c.keys c.plan.rank (decisions log)

theorem sorted (run : Recorded (driven driver c.original.graph cfg policy vote) Prod.fst
      (c.start xs mem).1 ((c.start xs mem).2,host) ticks log done last) :
    Chain c.plan c.keys.length (decisions log) := by
  have found : Machine.findProc c.original.graph target = .ok c.worker := by
    unfold Machine.findProc
    rw [c.original.lexical.selected]
  exact Order.collect run.hosted (.active (Order.Cursor.entry found (.inr c.count)))

/-- Every host history on this graph has a matching policy
    among the checked cases, including incomplete prefixes. -/
theorem identified (run : Recorded (driven driver c.original.graph cfg policy vote) Prod.fst
      (c.start xs mem).1 ((c.start xs mem).2,host) ticks log done last) :
    let id := denialKey (decisions log)
    id ∈ c.choices ∧ Mask.agrees id.toList policy log ∧ Launches c.keys (c.events log) := by
  have chain := c.sorted run
  refine ⟨choice_mem chain,Order.admitted chain (observed c.closed run),?_⟩
  simpa [events] using ordered (keys := c.keys) chain (Nat.le_refl _)

/-- Recover the lexical program's answer under the actual
    sequence of decisions. The original words, borrowed views
    and final memory determine the complete caller observation. -/
theorem actual (align : aligned c.worker xs) (valid : c.assumptions xs mem)
    (run : Recorded (driven driver c.original.graph cfg policy vote) Prod.fst
      (c.start xs mem).1 ((c.start xs mem).2,host) ticks log (.returned stop hs bs) (w,last)) :
    Launches c.keys (c.events log) ∧ Answer c.original (denied (c.events log)) policy xs mem stop w.memory ∧ last = host := by
  obtain ⟨present,same,log⟩ := c.identified run
  refine ⟨log,?_⟩
  rw [events,remap]
  exact Instance.observed (c.instances _ present) align (valid _ present) run same

theorem completed (align : aligned c.worker xs) (valid : c.assumptions xs mem)
    (run : Hosted.run driver c.original.graph cfg policy (c.start xs mem).1 ((c.start xs mem).2,host)
      ticks vote = .ok (.returned stop hs bs,w,last)) :
    ∃ log, Recorded (driven driver c.original.graph cfg policy vote) Prod.fst
      (c.start xs mem).1 ((c.start xs mem).2,host) ticks log (.returned stop hs bs) (w,last) ∧
      Launches c.keys (c.events log) ∧ Answer c.original (denied (c.events log)) policy xs mem stop w.memory ∧ last = host := by
  obtain ⟨log,trace⟩ := hosted_log run
  exact ⟨log,trace,c.actual align valid trace⟩

end Catalog

end ViveProofs.Scheduling.Admission
