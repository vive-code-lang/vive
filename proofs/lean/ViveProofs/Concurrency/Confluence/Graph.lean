-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Confluence.Completion
import Vive.Core.Reference.Interleaving.Closed
import Vive.Core.Reference.Interleaving.Runnable.Certificate

/-! The instruction inventory of a selected graph can discharge the
    confluence premise for every typed input and every successful run. -/
namespace ViveProofs.Concurrency.Confluence
open Vive.Core Reference Interleaving
open Vive.Compiler.Correspondence.Scheduling (turn phase)

def Known (p : Checked) (names : List String) (a : Thread) :=
  Hosted.Registered p names a.frame.proc ∧ a.frame.pc < a.frame.proc.code.size

def accepts (a : Thread) (mode : Proc → Instr → Bool) := a.frame.proc.code[a.frame.pc]?.any (mode a.frame.proc.decl)

def inventory (p : Checked) (mode : Proc → Instr → Bool) := p.procs.all fun q => q.code.all (mode q.decl)

theorem Known.accepts (here : Known p ns a) (fit : inventory p mode) : accepts a mode := by
  obtain ⟨name,_,seen⟩ := here.1
  have member := List.mem_of_find?_eq_some (Checked.findProc?_eq _ _ ▸ seen)
  have ok := List.all_eq_true.mp fit _ member
  simp only [Confluence.accepts,getElem?_pos a.frame.proc.code a.frame.pc here.2,Option.any_some]
  exact Array.all_eq_true.mp ok _ _

theorem accepts.mono (here : accepts a mode) (ok : ∀ d i, mode d i = true → other d i = true) : accepts a other := by
  unfold accepts at here ⊢
  cases pc : a.frame.proc.code[a.frame.pc]? <;> simp [pc] at here ⊢
  exact ok _ _ here

theorem visits {scope : Hosted.Certificate src p name} (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args)
    (ran : Schedule.run p cfg policy (Runnable.boot scope.proc args m).1 (Runnable.boot scope.proc args m).2 ticks = .ok (t,v)) :
    Hosted.Visits src p scope.frame.names policy scope.proc args t := by
  have answers : Hosted.Respondent p scope.frame.names Hosted.closed := fun _ _ _ _ _ _ _ _ _ _ h => by cases h
  have run := Hosted.ordinarySchedule (driver := Hosted.closed) (host := ()) ran
  exact (Hosted.prefixes (c := scope) typed answers run).1.visits scope.control

def covers (p : Checked) := inventory p (fun _ => instruction)

private theorem here (good : inventory p mode) (live : Hosted.Visits src p names policy q args t) :
    (picked tick t).all (fun a => accepts a mode) := by
  induction live generalizing tick with
  | active h =>
    simp only [picked,List.all_cons,List.all_nil,Bool.and_true]
    exact Known.accepts ⟨h.site.known,h.inside⟩ good
  | done => rfl
  | joining _ _ _ _ _ _ il ir =>
    simp only [picked]
    split <;> first | exact il | exact ir | rfl

private theorem seen (good : inventory p mode) (before : ∀ {xs u z}, Schedule.run p cfg policy t w xs = .ok (u,z) →
    Hosted.Visits src p names policy q args u) : (frames p cfg policy t w ticks).all (fun a => accepts a mode) := by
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

theorem inventory.history {scope : Hosted.Certificate source p name} (good : inventory p mode)
    (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args) :
    (frames p cfg policy (Runnable.boot scope.proc args m).1 (Runnable.boot scope.proc args m).2 ticks).all (fun a => accepts a mode) := by
  apply seen (src := source) (q := scope.proc) (args := args) (names := scope.frame.names) good
  intro xs t w ran
  exact visits typed ran

theorem covers.eligible {scope : Hosted.Certificate source p name} (good : covers p)
    (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args) :
    (frames p cfg policy (Runnable.boot scope.proc args m).1 (Runnable.boot scope.proc args m).2 ticks).all Thread.eligible :=
  inventory.history (mode := fun _ => instruction) (scope := scope) good typed

theorem covers.converges {scope : Hosted.Certificate source p name} (good : covers p)
    (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args)
    (ran : Schedule.run p cfg policy (Runnable.boot scope.proc args m).1 (Runnable.boot scope.proc args m).2 ticks =
      .ok (.returned (.returned ok slots) hs bs,z)) :
    Converges p cfg policy (job (Runnable.boot scope.proc args m).1)
      (elapsed p cfg policy (Runnable.boot scope.proc args m).1 (Runnable.boot scope.proc args m).2 ticks) ok slots
      (frames p cfg policy (Runnable.boot scope.proc args m).1 (Runnable.boot scope.proc args m).2 ticks) :=
  Confluence.converges ran (covers.eligible (scope := scope) good typed)

end ViveProofs.Concurrency.Confluence
