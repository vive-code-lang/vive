-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Scopes
import ViveProofs.Scheduling.Scope.Usage.Direct
import ViveProofs.Scheduling.Scope.Usage.Returns
import ViveProofs.Scheduling.Scope.Usage.Selection
import ViveProofs.Scheduling.Scope.Usage.Pattern
import ViveProofs.Scheduling.Scope.Usage.Loops

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Concurrency (readScope scope_tail_size)

private theorem scoped_rule (bs : Bodies (.taskScope group raw)) :
    Controls (command (.taskScope group raw)) (check (.taskScope group raw) capture) := by
  intro s t flag ok
  have tail : ∀ plan, Parsed group raw plan → Controls (ofBlock plan.tail) (Elaboration.statements plan.tail) := by
    intro plan parsed
    have bound := scope_tail_size ((scope_iff (path := "")).mpr parsed)
    exact bs _ (by simp; omega)
  obtain ⟨plan,parsed,_,law⟩ := closed (visit := fun xs => Elaboration.statements xs) (statement_closed ok) tail
  have parsed_ : readScope "" group raw = .ok ⟨plan,scope_tail_size ((scope_iff (path := "")).mpr parsed)⟩ :=
    (read_iff ..).mpr parsed
  simpa only [command,ofStmt,parsed_] using law

theorem statement (bs : Bodies st) : Controls (command st) (check st cap) := by
  cases st with
  | bind | assign | store | unpack | assignField | capture | usingOwner => exact simple True.intro
  | ret => exact returned _ _
  | transfer => exact transferred _
  | branch => exact conditional (bs _ (by simp; omega)) (bs _ (by simp; omega))
  | matchValue =>
    apply matchStmt
    rintro ⟨_,_,b⟩ mem
    have size := Array.sizeOf_lt_of_mem mem
    exact bs b (by simp at size ⊢; omega)
  | patternBind => exact pattern (bs _ (by simp; omega))
  | loop => exact while_ (bs _ (by simp; omega))
  | count => exact count_ (bs _ (by simp; omega))
  | taskScope => exact scoped_rule bs

end ViveProofs.Scheduling.Scope.Usage
