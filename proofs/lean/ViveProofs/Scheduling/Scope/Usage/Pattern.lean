-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Bindings

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

private def fallback (arm : Solve Bool) (bind_ : Solve Unit) (site : Site) (msg : String) : Solve Bool := do
  let pending := (← get).pending
  unless ← nested arm do atSite site "S_CONTROL" msg
  modify fun q => {q with pending}
  bind_
  return false

private theorem fallback_rule (h : Controls paths body) (assign : Still bind_ false) :
    Controls (either idle paths) (fallback body bind_ site msg) := by
  intro s t flag ok
  simp [fallback,ViveProofs.Parser.reads_ite,and_assoc] at ok
  obtain ⟨mid,nest,⟨_,placed⟩,rfl⟩ := ok
  have checked := h.checks.nested.success nest
  simp [nested,and_assoc,-Bool.exists_bool] at nest
  obtain ⟨_,_,ran,_,rfl⟩ := nest
  have flow : Flow s mid paths true := ⟨checked,(h _ _ _ ran).2⟩
  have declared := assign.success placed
  have heard := otherwise flow
  exact ⟨by simpa using heard.followed declared,fun _ => rfl⟩

private theorem stopped {p : Solve Bool} : Controls path (atSite site code msg >>= fun (_ : Unit) => p) := by
  intro _ _ _ h
  cases h

theorem pattern (h : Controls (ofBlock b) (Elaboration.statements b)) :
    Controls (command (.patternBind tag names value b)) (check (.patternBind tag names value b) top) := by
  simp only [command,ofStmt,check,Elaboration.statement,pure_bind,bind_pure]
  apply Controls.then_ (beforeMatch value)
  intro ty
  apply Controls.before Still.get
  intro env
  split
  · exact stopped
  split
  · exact stopped
  have rule := fallback_rule h (bindOutcomeFields_still tag names ty) (site := tag.toSite)
    (msg := "pattern binding else must return, break or continue on every path")
  simp only [fallback,pure_bind] at rule
  exact rule

end ViveProofs.Scheduling.Scope.Usage
