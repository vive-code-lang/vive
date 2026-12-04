-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Local
import ViveProofs.Scheduling.Admission.Dynamic.Caller
import ViveProofs.Concurrency.Serial.Invocation
import Vive.Core.Reference.Provider.Invocation

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Machine (Frame Continuation Stop)
open ViveProofs.Concurrency.Serial (Known)
variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Frame}
open Interleaving (gather)
open ViveProofs.Concurrency.Serial (restored)
open Machine (findProc frame)
open Provider (save)

namespace Engine

theorem Passage.started (run : e.Passage p pol f ks x count result_ z) :
    ∃ next bits, e.step p pol f ks x.1 x.2 next bits := by cases run <;> exact ⟨_,_,by assumption⟩

variable {arm : Parallel.Arm} (site : f.proc.code[f.pc]? = some (.step (.call arm.name types arm.slots []) y n))
include site

theorem resolve_step {x : Memory × σ} (body_ : e.Body p arm.name) (go : e.step p pol f stack x.1 x.2 next host_) :
    ∃ child, findProc p arm.name = .ok child ∧ child.decl.nativeLeaf.isNone := by
  rw [Engine.step,asked site body_] at go
  have one := go.1
  have prep : prepareCall f.slots arm.slots [] = .ok (some (gather f.slots arm,[])) := rfl
  simp only [Machine.advance,site,prep,bind,Except.bind] at one
  cases q : findProc p arm.name <;> simp only [q] at one
  · contradiction
  split at one
  · contradiction
  · rename_i h
    exact ⟨_,rfl,by simpa using h⟩

theorem enter {x : Memory × σ} (child : findProc p arm.name = .ok q) (local_ : q.decl.nativeLeaf.isNone) :
    e.step p pol f stack x.1 x.2
      (.next (frame q (gather f.slots arm)) (save f arm.slots [] y n :: stack) x.1) x.2 := by
  have prep : prepareCall f.slots arm.slots [] = .ok (some (gather f.slots arm,[])) := rfl
  have plain : request f = false := by simp [request,site]
  have raw : Machine.advance p (e.choose pol f x.2) f stack x.1 =
      .ok (.next (frame q (gather f.slots arm)) (save f arm.slots [] y n :: stack) x.1) := by
    simp [Machine.advance,site,prep,child,Option.isNone_iff_eq_none.mp local_,save,bind,Except.bind,pure,Except.pure]
  simpa [Engine.after,plain] using local_step raw

/-- A completed serial call preserves the remaining grant stream
    across the saved caller, including nested launches. -/
theorem invocation (body_ : e.Body p arm.name) (run : e.Passage p pol f stack x count (.returned tag slots) z) :
    ∃ child i j ok out mid, findProc p arm.name = .ok child ∧ i+j+1 = count ∧
      e.Passage p pol (frame child (gather f.slots arm)) [] x i (.returned ok out) mid ∧
      e.Passage p pol (restored f arm (if ok then y else n) out) stack mid j (.returned tag slots) z := by
  obtain ⟨_,_,go⟩ := run.started
  obtain ⟨q,sel,plain⟩ := resolve_step site body_ go
  obtain ⟨k,rfl,more⟩ := run.continuing (y := x) (enter site sel plain)
  obtain ⟨i,j,b,out,m,rfl,first,tail⟩ := more.cut
  exact ⟨q,i,j,b,out,m,sel,rfl,first,tail⟩

theorem composed (child : findProc p arm.name = .ok q) (plain : q.decl.nativeLeaf.isNone)
    (first : e.Passage p pol (frame q (gather f.slots arm)) [] x i (.returned ok out) mid)
    (tail : e.Passage p pol (restored f arm (if ok then y else n) out) stack mid j tag z) :
    e.Passage p pol f stack x (i+j+1) tag z :=
  .more (enter site child plain) (first.attach tail)

end Engine

theorem Passage.started (run : Passage p pol f ks x count result_ z) :
    ∃ next bits, Transition p pol f ks x.1 x.2 next bits :=
  Engine.Passage.started (e := Engine.fixed) run

variable {arm : Parallel.Arm} (site : f.proc.code[f.pc]? = some (.step (.call arm.name types arm.slots []) y n))
include site

/-- A completed serial call preserves the remaining grant stream
    across the saved caller, including nested launches. -/
theorem invocation (run : Passage p pol f stack x count (.returned tag slots) z) :
    ∃ child i j ok out mid, findProc p arm.name = .ok child ∧ i+j+1 = count ∧
      Passage p pol (frame child (gather f.slots arm)) [] x i (.returned ok out) mid ∧
      Passage p pol (restored f arm (if ok then y else n) out) stack mid j (.returned tag slots) z :=
  Engine.invocation site Engine.fixed_body run

theorem composed (child : findProc p arm.name = .ok q) (plain : q.decl.nativeLeaf.isNone)
    (first : Passage p pol (frame q (gather f.slots arm)) [] x i (.returned ok out) mid)
    (tail : Passage p pol (restored f arm (if ok then y else n) out) stack mid j tag z) :
    Passage p pol f stack x (i+j+1) tag z :=
  Engine.composed (e := Engine.fixed) site child plain first tail

end ViveProofs.Scheduling.Admission.Dynamic
