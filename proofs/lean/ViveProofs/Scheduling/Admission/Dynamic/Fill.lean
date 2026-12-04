-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Monitor

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Interference (bounded)
open Interference.Residency (world)
open Vive.Compiler.Correspondence.Tasks.History (child)

namespace Fill

def state (s : World × σ) := (world s.1,s.2)
def extent (s : World × σ) := s.1.memory.regions.size
abbrev Fit (t : Task) := ∀ a ∈ leaves (job t), Confluence.accepts a (fun _ => bounded)

private theorem joined (wait : ∀ side, turn i l r ≠ .child side)
    (ok : Scheduler.visit f i s (.joining a site cut l r) = .ok (t,z)) :
    Scheduler.visit f i (state s) (.joining a site cut l r) = .ok (t,state z) ∧ extent z = extent s := by
  induction l using forms <;> induction r using forms
  all_goals try exact (wait _ rfl).elim
  all_goals rw [Scheduler.visit.eq_def] at ok ⊢
  all_goals first
    | (cases ok; exact ⟨rfl,rfl⟩)
    | (obtain ⟨_,h,ok⟩ := Result.bind_ok ok; cases ok; dsimp only; rw [h]; exact ⟨rfl,rfl⟩)

private theorem nested {b : Branch} (dir : b.selected i t)
    (ok : Scheduler.visit f (i/2) (state s) t = .ok (u,state z) ∧ extent z = extent s) :
    Scheduler.visit f i (state s) (b.place t) = .ok (b.place u,state z) ∧ extent z = extent s := by
  rw [b.visit dir,ok.1]
  exact ⟨rfl,ok.2⟩

def Copies (d : Hosted.Driver σ) (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (a : Activation) (s : World × σ) (bits : Bits) :=
  ∀ {u z}, take d p cfg policy 0 s (.active a) bits = .ok (u,z) →
    take d p cfg policy 0 (state s) (.active a) bits = .ok (u,state z) ∧ extent z = extent s

theorem ordinary (no : Provider.Replay.request? p a.frame = none) (fit : Confluence.accepts (thread a) (fun _ => bounded)) :
    Copies d p cfg policy a s bits := by
  intro u z go
  obtain ⟨act,keep⟩ := active_empty no go
  have allow : supports (thread a) := Confluence.accepts.mono fit fun _ _ => bounded.supported
  have fill_ := Interference.Residency.active fit act
  refine ⟨?_,bounded.size fit (Interference.active allow act)⟩
  unfold state
  rw [keep]
  exact restore_active_empty no fill_

theorem copied (good : ∀ a, pick i t = some a → Copies d p cfg policy a s bits) (go : take d p cfg policy i s t bits = .ok (u,z)) :
    take d p cfg policy i (state s) t bits = .ok (u,state z) ∧ extent z = extent s := by
  induction t generalizing i u with
  | returned => cases go; exact ⟨rfl,rfl⟩
  | active a => exact good a rfl go
  | joining a site cut l r il ir =>
    cases sel : turn i l r with
    | child side =>
      cases side <;> simp only [pick,sel] at good
      · obtain ⟨_,one,rfl⟩ := child (b := ⟨a,site,cut,.left,r⟩) sel go
        exact nested (b := ⟨a,site,cut,.left,r⟩) sel (il good one)
      · obtain ⟨_,one,rfl⟩ := child (b := ⟨a,site,cut,.right,l⟩) sel go
        exact nested (b := ⟨a,site,cut,.right,l⟩) sel (ir good one)
    | collect | propagate => exact joined (fun _ => by rw [sel]; simp) go

theorem localStep (no : ∀ a, pick i t = some a → Provider.Replay.request? p a.frame = none) (good : Fit t)
    (go : take d p cfg policy i s t bits = .ok (u,z)) :
    take d p cfg policy i (state s) t bits = .ok (u,state z) ∧ extent z = extent s :=
  copied (fun a loc => ordinary (no a loc) (good _ (pick_mem loc))) go

theorem step (closed : Closed p) (good : Fit t) (go : take d p cfg policy i s t bits = .ok (u,z)) :
    take d p cfg policy i (state s) t bits = .ok (u,state z) ∧ extent z = extent s :=
  localStep (fun _ _ => Closed.absent closed) good go

private theorem simulate {e : Session σ} (closed : Closed e.graph) (fit : ∀ {t s}, e.Seen t s → Fit t) (init : e.Seen t s)
    (script : e.follows t s b xs u z r) : e.follows t (state s) b xs u (state z) r ∧ extent z = extent s := by
  induction script with
  | nil => exact ⟨.nil,rfl⟩
  | cons one _ ih =>
    obtain ⟨meet,size⟩ := step closed (fit init) one
    obtain ⟨tail,len⟩ := ih (init.after one)
    exact ⟨.cons meet tail,len.trans size⟩

theorem copy (c : Interference.Certificate raw p key) (all : Interference.inventory p (fun _ => bounded))
    (typed : FrameOccupancy.Composition.Inputs p.records c.scope.proc.decl args)
    (seen_ : (boot c d cfg policy args m h).Seen t s) :
    (boot c d cfg policy args (Interference.Residency.fill m) h).Seen t (state s) ∧ extent s = m.regions.size := by
  let e := boot c d cfg policy args m h
  have good {t z} (past : e.Seen t z) : Fit t :=
    fun a hit => ((Interference.known (visits c typed past)).2 a hit).accepts all
  obtain ⟨_,_,run_⟩ := seen_
  obtain ⟨_,script⟩ := scripted run_ (fun _ => true)
  obtain ⟨copy_,size⟩ := simulate (e := e) c.closed good e.initial_seen script
  exact ⟨Session.seen copy_,size⟩

end Fill

end ViveProofs.Scheduling.Admission.Dynamic
