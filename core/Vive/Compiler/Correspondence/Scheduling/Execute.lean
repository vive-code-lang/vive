-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Recording
import Vive.Core.Reference.Interleaving.Execute

/-! The built-in runner starts both programs with the same bank
    allocation and original grants. It checks for completion before
    each tick and publishes the same per-bank release receipts. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference Interleaving

theorem Site.boot (site : Site p scope a b 0 0) :
    Together p scope Eq (Scheduler.boot a args grants m who) (Scheduler.boot b args grants m who) := by
  unfold Scheduler.boot
  rw [site.header.locals]
  exact ⟨site.start _ _ _,rfl⟩

private theorem Advance.finish {x y : Result (Scheduler.Task × Scheduler.World)}
    (h : Advance p scope Eq x y) :
    (x >>= Schedule.finish fuel).map output = (y >>= Schedule.finish fuel).map output := by
  have finished : Results (fun a b => output a = output b) (x >>= Schedule.finish fuel) (y >>= Schedule.finish fuel) := by
    apply h.bind
    rintro ⟨_,u⟩ ⟨_,v⟩ ⟨tasks,worlds⟩
    change u = v at worlds
    subst v
    cases tasks <;> rfl
  exact finished.projection output output (fun _ _ h => h)

private theorem TogetherTrace.reports (h : TogetherTrace p scope Eq
    (trace (stock p cfg policy) id t w ticks) (trace (stock q cfg policy) id u v other)) :
    (Schedule.run p cfg policy t w ticks >>= Schedule.finish fuel).map output =
      (Schedule.run q cfg policy u v other >>= Schedule.finish fuel).map output := by
  have results := h.2
  rw [stock_result,stock_result] at results
  exact results.finish

/-- Equality for the actual round-robin runner at every fuel budget,
    including an exhaustion error. Synchronous faults retain their
    unwound state, with source location text erased. -/
theorem execute (cert : Certificate p q root)
    (one : p.findProc? root = some a) (two : q.findProc? root = some b) :
    (Scheduler.execute p a args grants cfg policy fuel m).map output =
      (Scheduler.execute q b args grants cfg policy fuel m).map output := by
  rw [Schedule.execute_eq,Schedule.execute_eq]
  have pair := (cert.root one two).boot (args := args) (grants := grants) (m := m) (who := 17)
  exact (pair.1.clock pair.2 (fun _ _ eq => eq) (stock_handlers cert) (List.range fuel)).reports

end Vive.Compiler.Correspondence.Scheduling
