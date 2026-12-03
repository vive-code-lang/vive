-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.Step
import Vive.Compiler.Optimization.Banks.Launch

/-! Lift ordinary active-frame comparisons to pending forks. The
completion of each arm supplies its declared argument prefix. -/
namespace Vive.Compiler.Optimization.Scheduled.Replay
open Core Reference Scheduler
open Banks (Context state Rows atFrame parked keys)
open Visibility (PrefixEqual)
open Correspondence.Scheduling (phase)
variable {p q : Checked} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {names : Names}

inductive Tree (p : Checked) (policy : RunPolicy) (names : Names) : Nat → Task → Task → Prop where
  | active (chain : Chain p policy names width a b) (live : Live p policy a.proc b.proc pc s t ls rs) :
      Tree p policy names width (.active (atFrame a pc s h ls)) (.active (atFrame b pc t h rs))
  | done (slots : PrefixEqual width s t) (stored : keys ls = keys rs) :
      Tree p policy names width (.returned (.returned ok s) held ls) (.returned (.returned ok t) held rs)
  | joining (chain : Chain p policy names width a b) (prior : Live p policy a.proc b.proc pc s s ls rs)
      (before : Parallel.site a.proc pc = .ok f) (after : Parallel.site b.proc pc = .ok f)
      (left : Tree p policy names f.left.slots.length x y) (right : Tree p policy names f.right.slots.length x' y') :
      Tree p policy names width (.joining (parked a pc s h ls f) f cut x x') (.joining (parked b pc s h rs f) f cut y y')

theorem Tree.phase (ok : Tree p policy names total x z) : phase x = phase z := by cases ok <;> rfl

inductive Sync (p : Checked) (policy : RunPolicy) (names : Names) (width : Nat) : Banks.Process → Banks.Process → Prop where
  | error : Sync p policy names width none none
  | next (live : Tree p policy names width x y) : Sync p policy names width (some (x,w)) (some (y,w))

theorem sync (base : Paired p policy names width x y) : Sync p policy names width x y := by
  cases base with
  | error => exact .error
  | next chain live => exact .next (.active chain live)
  | done same => exact .next (.done (fun _ _ => rfl) same)

abbrev One (p q : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (names : Names) (width i : Nat)
    (x y : Task) (w : World) := Sync p policy names width (Banks.tick p cfg policy i (some (x,w))) (Banks.tick q cfg policy i (some (y,w)))

def MatchStep (p q : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (names : Names) (width i : Nat)
    (x y : Task) (w : World) :=
  ∀ z v, Scheduler.step q cfg policy i w y = .ok (z,v) →
    ∃ count u, 1 ≤ count ∧ count ≤ 3 ∧ Burst p cfg policy i count x w u v ∧ Tree p policy names width u z

theorem Sync.expose (h : Sync p policy names width before (some (t,w))) :
    ∃ u, before = some (u,w) ∧ Tree p policy names width u t := by
  cases h with | next live => exact ⟨_,rfl,live⟩

theorem single (known : One p q cfg policy names width i x y w) : MatchStep p q cfg policy names width i x y w := by
  intro z v run
  have move : Banks.tick q cfg policy i (some (y,w)) = some (z,v) := by simp [Banks.tick,run,Except.toOption]
  unfold One at known
  rw [move] at known
  obtain ⟨u,at_,pair⟩ := known.expose
  exact ⟨1,u,by omega,by omega,.one (tick at_),pair⟩

theorem return_ {a b : Context} (path : Chain p policy names total a b) (live : Live p policy a.proc b.proc pc s t ls rs)
    (src : a.proc.code[pc]? = some (.ret ok)) (dst : b.proc.code[pc]? = some (.ret ok))
    (show_ : Visible (positions p a.proc b.proc pc) a.proc.decl.args.length) :
    One p q cfg policy names total i (.active (atFrame a pc s held ls)) (.active (atFrame b pc t held rs)) w := by
  have same : PrefixEqual a.proc.decl.args.length s t := fun j hj => slot live.agree (show_ ⟨j,hj⟩)
  change Sync p policy names total (Banks.tick p cfg policy i (state a pc s held ls w)) (Banks.tick q cfg policy i (state b pc t held rs w))
  cases path with
  | root =>
    simp only [Context.root] at src dst
    rw [Banks.ret_tick src,Banks.ret_tick dst]
    exact .next (.done same live.banks)
  | push prev earlier l r visible marks _ _ len =>
    simp only [Context.call] at src dst same
    rw [len] at same
    rw [Banks.resume_tick src,Banks.resume_tick dst]
    cases (Scheduler.rejoin _ _ _).toOption with
    | none => exact .error
    | some _ => exact .next (.active prev (earlier.resumed l r visible marks live.banks same))

end Vive.Compiler.Optimization.Scheduled.Replay
