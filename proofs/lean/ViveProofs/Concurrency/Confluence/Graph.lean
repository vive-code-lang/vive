-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Confluence.Completion
import Vive.Core.Reference.Interleaving.Closed
import Vive.Core.Reference.Interleaving.Runnable.Certificate

/-! The instruction inventory of a selected graph can discharge the
    confluence premise for every typed input and every successful run. -/
namespace ViveProofs.Concurrency.Confluence
open Vive.Core Reference Interleaving
open Vive.Compiler.Correspondence.Scheduling (turn phase)

def covers (p : Checked) := p.procs.all fun q => q.code.all instruction

private theorem ready (good : covers p) (live : Hosted.Live src p names policy q args a) : (thread a).eligible := by
  obtain ⟨name,_,known⟩ := live.site.known
  have member := List.mem_of_find?_eq_some (Checked.findProc?_eq p name ▸ known)
  have ok := List.all_eq_true.mp good _ member
  simp only [Thread.eligible,thread,getElem?_pos a.frame.proc.code a.frame.pc live.inside,Option.any_some]
  exact Array.all_eq_true.mp ok _ _

private theorem here (good : covers p) (live : Hosted.Visits src p names policy q args t) :
    (picked tick t).all Thread.eligible := by
  induction live generalizing tick with
  | active h => simp [picked,ready good h]
  | done => rfl
  | joining _ _ _ _ _ _ il ir =>
    simp only [picked]
    split <;> first | exact il | exact ir | rfl

private theorem seen (good : covers p) (before : ∀ {xs u z}, Schedule.run p cfg policy t w xs = .ok (u,z) →
    Hosted.Visits src p names policy q args u) : (frames p cfg policy t w ticks).all Thread.eligible := by
  induction ticks generalizing t w with
  | nil => rfl
  | cons tick rest ih =>
    have local_ := here (tick := tick) good (before (xs := []) rfl)
    by_cases live : phase t = .live
    case neg => simp [frames,observe,live]
    cases first : Scheduler.step p cfg policy tick w t <;> simp only [frames,observe,if_pos live,first]
    · rfl
    rename_i pair
    obtain ⟨u,z⟩ := pair
    simp only [List.all_append,Bool.and_eq_true]
    refine ⟨local_,ih ?_⟩
    intro xs v m ran
    exact before (xs := tick::xs) (by rw [Schedule.run,first]; exact ran)

theorem covers.eligible {scope : Hosted.Certificate source p name} (good : covers p)
    (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args) :
    (frames p cfg policy (Runnable.boot scope.proc args m).1 (Runnable.boot scope.proc args m).2 ticks).all Thread.eligible := by
  apply seen (src := source) (q := scope.proc) (args := args) (names := scope.frame.names) good
  intro xs t w ran
  have answers : Hosted.Respondent p scope.frame.names Hosted.closed := fun _ _ _ _ _ _ _ _ _ _ h => by cases h
  have run := Hosted.ordinarySchedule (driver := Hosted.closed) (host := ()) ran
  exact (Hosted.prefixes (c := scope) typed answers run).1.visits scope.control

theorem covers.converges {scope : Hosted.Certificate source p name} (good : covers p)
    (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args)
    (ran : Schedule.run p cfg policy (Runnable.boot scope.proc args m).1 (Runnable.boot scope.proc args m).2 ticks =
      .ok (.returned (.returned ok slots) hs bs,z)) :
    Converges p cfg policy (job (Runnable.boot scope.proc args m).1)
      (elapsed p cfg policy (Runnable.boot scope.proc args m).1 (Runnable.boot scope.proc args m).2 ticks) ok slots
      (frames p cfg policy (Runnable.boot scope.proc args m).1 (Runnable.boot scope.proc args m).2 ticks) :=
  Confluence.converges ran (covers.eligible (scope := scope) good typed)

end ViveProofs.Concurrency.Confluence
