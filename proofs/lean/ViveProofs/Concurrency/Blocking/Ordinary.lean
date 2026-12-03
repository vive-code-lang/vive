-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Frames
import Vive.Core.Reference.ParallelReturn

/-! # An ordinary turn in the wait network

    A successful machine instruction advances the selected actor.
    A denied allocation follows its refusal edge with the original
    slots. The physical and modeled worlds retain the same live
    handles in either case. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Reference.Interleaving
open Effects.Control (Handles Execution)
open Progress (Resources)

variable {contracts : Effects.Control.Contracts}
variable {p : Checked} {cert : Effects.Control.Certificate p name contracts} {a : Activation}

def Moves (c : Effects.Control.Certificate p name contracts) (env : Handles) (who : Actor) (v : State)
    (resources : Resources) (t : Task) :=
  ∃ w n, Execution c env w n ∧ n.resources = resources ∧ Patch who t v n

theorem same (h : Execution cert env w v) (map : Aligned who t v) : Moves cert env who v v.resources t :=
  ⟨w,v,h,rfl,map.same⟩

inductive Instruction (a : Activation) : Instr → Prop where
  | regular (plain : Hosted.ordinary ins) : Instruction a ins
  | bank : Instruction a (.step (.bank op) y n)
  | fork (site : Parallel.site a.frame.proc a.frame.pc = .ok f) : Instruction a (.step .joinStart y n)

theorem classified (h : Execution cert env w v) (pick : v.actors.lookup who = some (.run (live a)))
    (body : Body p a) : ∃ ins, a.frame.proc.code[a.frame.pc]? = some ins ∧ Instruction a ins := by
  obtain ⟨t,hit,tracks⟩ := h.active pick
  have ok := Effects.Control.classified cert.closed h.history hit
  have nm : t.active.name = a.frame.proc.decl.name := tracks.current.name
  have pc : t.active.pc = a.frame.pc := tracks.current.pc
  simp only [Effects.Control.observe,nm,pc,body.present,body.plain,Bool.false_eq_true,↓reduceIte,bind,Except.bind] at ok
  cases ins : a.frame.proc.code[a.frame.pc]? <;> simp only [ins] at ok
  · contradiction
  rename_i op
  refine ⟨op,rfl,?_⟩
  by_cases reg : Hosted.ordinary op = true
  · exact .regular reg
  unfold Hosted.ordinary at reg
  split at reg <;> try contradiction
  all_goals
    first | exact .bank | (simp [Effects.Control.instruction] at ok; done) | skip
  simp only [Effects.Control.instruction,pc] at ok
  obtain ⟨_,site,_⟩ := Result.bind_ok ok
  exact .fork site

private theorem outside (site : a.frame.proc.code[a.frame.pc]? = some ins) (plain : Hosted.ordinary ins) :
    ∀ y n, a.frame.proc.code[a.frame.pc]? ≠ some (.step .joinStart y n) := by
  intro _ _ other
  cases site.symm.trans other
  contradiction

private theorem allocation (ordinary : Hosted.ordinary (.step op y n)) (eligible : Reference.Provider.canRefuse op) :
    Reference.Provider.allocation op := by
  cases op <;> first | rfl | contradiction

theorem ordinary (h : Execution cert env w v) (map : Aligned who (.active a) v) (body : Body p a)
    (site : a.frame.proc.code[a.frame.pc]? = some op) (plain : Hosted.ordinary op)
    (action : Hosted.Action p policy mem (.active a) next last) :
    Moves cert env who v v.resources next := by
  have hit := map.running
  have out := outside site plain
  cases action with
  | same => exact same h map
  | denied loc allow =>
    cases site.symm.trans loc
    obtain ⟨_,next⟩ := h.denied hit body.present body.plain loc (allocation plain allow)
    exact ⟨_,_,next,rfl,map.edit _ Leaf.active rfl⟩
  | scheduled loc effect =>
    cases site.symm.trans loc
    cases effect <;> contradiction
  | advance ran =>
    obtain ⟨_,next⟩ := h.step hit body.present body.plain out body.shaped ran
    exact ⟨_,_,next,rfl,map.edit _ Leaf.active rfl⟩
  | stop ran =>
    obtain ⟨_,next⟩ := h.step hit body.present body.plain out body.shaped ran
    exact ⟨_,_,next,rfl,map.edit _ Leaf.done rfl⟩
  | launch fork =>
    exact (out _ _ (Reference.ParallelReturn.site_calls _ _ _ fork).2.1).elim

end ViveProofs.Concurrency.Blocking
