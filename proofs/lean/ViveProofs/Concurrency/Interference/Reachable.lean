-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Projection
import Vive.Core.Reference.Interleaving.Runnable.Prefix

/-! A projected move from a reachable state is itself realized by
    extending that prefix with the specified selector tick. Hence a
    commuting pair stays in the domain of the entry invariants. -/
namespace ViveProofs.Concurrency.Interference
open Vive.Core Reference Interleaving
open Vive.Compiler.Correspondence
open Scheduler (Task World)
open Confluence (Job job elapsed)
open Vive.Runtime.Service (RunOptions)

abbrev State := Job × Memory

def state (t : Task) (w : World) : State := (job t,w.memory)

structure Source where
  graph : Checked
  cfg : RunOptions
  policy : RunPolicy
  start : Task
  world : World

abbrev Source.move (c : Source) (tick : Nat) (x y : State) :=
  Move (advance c.graph c.cfg c.policy) tick x.1 x.2 y.1 y.2

abbrev Source.run (c : Source) := Schedule.run c.graph c.cfg c.policy c.start c.world
abbrev Source.time (c : Source) := elapsed c.graph c.cfg c.policy c.start c.world

def Source.reaches (c : Source) (x : State) := ∃ t w ticks, c.run ticks = .ok (t,w) ∧ state t w = x

def Source.edge (c : Source) (x y : State) := c.reaches x ∧ ∃ tick, c.move tick x y

structure Valid (c : Source) (x : State) : Prop where
  clean : Clean x.1
  allowed : ∀ a ∈ leaves x.1, supports a
  independent : Independent (advance c.graph c.cfg c.policy) x.2 x.1

structure Connection (c : Source) : Prop where
  ready : Runnable.Throughout c.graph c.cfg c.policy Hosted.closed c.start c.world () (fun _ _ => true)
  valid : ∀ {x}, c.reaches x → Valid c x

private theorem Source.first (c : Source) : c.reaches (state c.start c.world) := ⟨_,_,[],rfl,rfl⟩

theorem Connection.extend {c : Source} (h : Connection c) (start : c.reaches x) (move : c.move tick x y) : c.reaches y := by
  obtain ⟨t,w,prior,ran,rfl⟩ := start
  obtain ⟨u,z,more⟩ := h.ready.stock (prior ++ [tick])
  have raw : Scheduler.step c.graph c.cfg c.policy tick w t = .ok (u,z) := by
    unfold Source.run at ran
    rw [Schedule.run_append,ran] at more
    change Schedule.run _ _ _ t w [tick] = _ at more
    obtain ⟨_,one,after⟩ := Result.bind_ok more
    cases after
    exact one
  have ok := h.valid ⟨t,w,prior,ran,rfl⟩
  have live : Scheduling.phase t = .live := (phase_job t).symm.trans move.live
  obtain ⟨same,mem⟩ := (project live ok.clean ok.allowed raw).unique move
  exact ⟨u,z,prior++[tick],more,Prod.ext same mem⟩

theorem Connection.diamond (h : Connection c) : Diamond c.edge := by
  rintro x y z ⟨seen,i,si⟩ ⟨_,j,sj⟩
  have a := h.extend seen si
  have b := h.extend seen sj
  rcases si.diamond sj (h.valid seen).independent (h.valid a).clean (h.valid b).clean with ⟨same,mem⟩ | ⟨m,t,l,r⟩
  · exact .inl (Prod.ext same mem)
  · exact .inr ⟨(t,m),⟨a,j,l⟩,b,i,r⟩

private theorem Connection.walk (h : Connection c) (start : c.reaches (state t w))
    (ran : Schedule.run c.graph c.cfg c.policy t w ticks = .ok (u,z)) :
    Chain c.edge (state t w) (elapsed c.graph c.cfg c.policy t w ticks) (state u z) := by
  induction ticks generalizing t w with
  | nil => cases ran; exact .stop
  | cons tick rest ih =>
    by_cases live : Scheduling.phase t = .live
    · obtain ⟨⟨s,v⟩,one,tail⟩ := Result.bind_ok ran
      have ok := h.valid start
      have step : c.move tick (state t w) (state s v) := project live ok.clean ok.allowed one
      simp only [elapsed,Confluence.observe,if_pos live,one]
      exact .next ⟨start,tick,step⟩ (ih (h.extend start step) tail)
    · cases t <;> try contradiction
      rw [Schedule.idle] at ran
      cases ran
      simp only [elapsed,Confluence.observed_idle]
      exact .stop

theorem Connection.path (h : Connection c) (ran : c.run ticks = .ok (u,z)) :
    Chain c.edge (state c.start c.world) (c.time ticks) (state u z) := h.walk c.first ran

theorem terminal {c : Source} : Normal c.edge (state (.returned result_ hs bs) w) := by
  rintro _ ⟨_,_,step⟩
  have live := step.live
  cases result_ <;> contradiction

private theorem length {p : Checked} (ran : Schedule.run p cfg policy t w ticks = .ok (u,z)) (live : Scheduling.phase u = .live) :
    elapsed p cfg policy t w ticks = ticks.length := by
  induction ticks generalizing t w with
  | nil => rfl
  | cons tick tail ih =>
    by_cases before : Scheduling.phase t = .live
    · obtain ⟨⟨_,_⟩,one,rest⟩ := Result.bind_ok ran
      simp only [elapsed,Confluence.observe,if_pos before,one]
      exact congrArg Nat.succ (ih rest)
    · cases t <;> try contradiction
      rw [Schedule.idle] at ran
      cases ran
      contradiction

theorem compare {c : Source} {R : α → α → Prop} {observe : Task → World → α}
    (diamond : Diamond R) (end_ : ∀ s h b w, Normal R (observe (.returned s h b) w))
    (path : ∀ {ticks u z}, c.run ticks = .ok (u,z) → Chain R (observe c.start c.world) (c.time ticks) (observe u z))
    (first : c.run xs = .ok (.returned result_ hs bs,w)) (run : c.run ys = .ok (u,z)) :
    (∀ {s held banks}, u = .returned s held banks → c.time xs ≤ ys.length) ∧
      (c.time xs ≤ ys.length → observe u z = observe (.returned result_ hs bs) w) := by
  obtain ⟨k,count,rest⟩ := (path first).remaining diamond (end_ _ _ _ _) (path run)
  constructor
  · rintro _ _ _ rfl
    have zero := (rest.terminal (end_ _ _ _ _)).1
    have paid : c.time ys ≤ ys.length := (Confluence.project (P := fun _ => True) (fun _ _ => trivial) run).1.within
    omega
  · intro enough
    have zero : k = 0 := by
      by_cases live : Scheduling.phase u = .live
      · have paid : c.time ys = ys.length := length run live
        omega
      · cases u <;> try contradiction
        exact (rest.terminal (end_ _ _ _ _)).1
    rw [zero] at rest
    exact rest.zero

theorem Connection.result (h : Connection c) (first : c.run xs = .ok (.returned result_ hs bs,w))
    (run : c.run ys = .ok (u,z)) :
    (∀ {s held banks}, u = .returned s held banks → c.time xs ≤ ys.length) ∧
      (c.time xs ≤ ys.length → (∃ held banks, u = .returned result_ held banks) ∧ z.memory = w.memory) := by
  have pair := Interference.compare (observe := state) h.diamond (fun _ _ _ _ => terminal) h.path first run
  exact ⟨pair.1,fun budget => ⟨job.done (congrArg Prod.fst (pair.2 budget)),congrArg Prod.snd (pair.2 budget)⟩⟩

theorem Connection.run (h : Connection c) (first : c.run xs = .ok (.returned result_ hs bs,w)) (budget : c.time xs ≤ ys.length) :
    ∃ held banks z, c.run ys = .ok (.returned result_ held banks,z) ∧ z.memory = w.memory := by
  obtain ⟨_,_,run⟩ := h.ready.stock ys
  obtain ⟨⟨_,_,rfl⟩,mem⟩ := (h.result first run).2 budget
  exact ⟨_,_,_,run,mem⟩

end ViveProofs.Concurrency.Interference
