-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Host
import Vive.Core.Reference.Interleaving.Launch

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation World Task)
open Vive.Runtime.Service (RunOptions)

/-- An admission vote matters only at an optional fork. -/
def Permits (admit : Activation → Bool) (a : Activation) : Prop :=
  ∀ y n, a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n) →
    a.frame.proc.decl.body[a.frame.pc]!.totalFork = false → admit a = true

theorem observed (ran : advance d p cfg policy a (w,h) = .ok (t,v,k)) :
    Activity d p cfg policy a w h t v k := by
  unfold advance Except.map at ran
  split at ran <;> try contradiction
  rename_i r _
  have event := r.property
  rw [Except.ok.inj ran] at event
  exact event

theorem refusedFork {policy : RunPolicy} (site : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (optional : a.frame.proc.decl.body[a.frame.pc]!.totalFork = false) :
    Scheduler.active p cfg {policy with admitParallel := false} a w =
      .ok (.active {a with frame := {a.frame with pc := n}},w) :=
  LaunchStep.runs (hit site) (.denied (by simp [launches,optional]))

theorem select_refused (site : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (optional : a.frame.proc.decl.body[a.frame.pc]!.totalFork = false) (off : admit a = false) :
    select d p cfg policy admit a (w,h) = .ok (.active {a with frame := {a.frame with pc := n}},w,h) := by
  simp only [select,site,optional,off,Bool.not_false,Bool.and_self,↓reduceIte,refusedFork site optional]
  rfl

theorem select_permitted (on : Permits admit a) :
    select d p cfg policy admit a wh = advance d p cfg policy a wh := by
  dsimp only [select]
  cases site : a.frame.proc.code[a.frame.pc]? with
  | none => rfl
  | some ins =>
    cases ins <;> try rfl
    case step op y n =>
      cases op <;> try rfl
      cases mandatory : a.frame.proc.decl.body[a.frame.pc]!.totalFork
      · rw [on y n site mandatory]; rfl
      · rfl

/-- A host turn either declines an optional launch without changing
    the world or records the selected scheduler or provider activity. -/
inductive SelectStep (d : Driver σ) (p : Checked) (cfg : RunOptions) (policy : RunPolicy)
    (admit : Activation → Bool) (a : Activation) (w : World) (h : σ) : Task × World × σ → Prop where
  | refused (site : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
      (optional : a.frame.proc.decl.body[a.frame.pc]!.totalFork = false) (off : admit a = false) :
      SelectStep d p cfg policy admit a w h (.active {a with frame := {a.frame with pc := n}},w,h)
  | advanced (on : Permits admit a) (event : Activity d p cfg policy a w h t v k) :
      SelectStep d p cfg policy admit a w h (t,v,k)

theorem select_step (ran : select d p cfg policy admit a (w,h) = .ok (t,v,k)) :
    SelectStep d p cfg policy admit a w h (t,v,k) := by
  by_cases on : Permits admit a
  · rw [select_permitted on] at ran
    exact .advanced on (observed ran)
  · simp only [Permits,Classical.not_forall,Bool.not_eq_true] at on
    obtain ⟨_,_,site,optional,off⟩ := on
    rw [select_refused site optional off] at ran
    cases ran
    exact .refused site optional off

end Vive.Core.Reference.Interleaving.Hosted
