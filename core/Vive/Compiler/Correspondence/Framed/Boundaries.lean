-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Emit

/-! A continuation remembers the last active cleanup. New actions
    unwind in reverse order until they reach that identity. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface.Frame (State Close Compile emit emitClose closeTo fallsThrough scopedBody withScope)

structure Rescue where
  target : Option String := none
  closing : List Close := []

def Rescue.enter (r : Rescue) (step : Close) : Rescue := {r with closing := step :: r.closing}
def Rescue.install (target : String) : Rescue := {target := some target}

def markOf (steps : List Close) := (steps.head?.map (·.id)).getD 0

inductive Boundary : List Close → Nat → List Close → Prop where
  | install (outer) : Boundary outer (markOf outer) []
  | enter (step : Close) : step.id ≠ keep → Boundary full keep pending →
      Boundary (step::full) keep (step::pending)

theorem Boundary.suffix (b : Boundary full keep pending) :
    ∃ outer, full = pending ++ outer ∧ markOf outer = keep := by
  induction b with
  | install outer => exact ⟨outer, rfl, rfl⟩
  | enter step _ _ ih =>
    obtain ⟨outer, eq, mark⟩ := ih
    exact ⟨outer, by rw [eq]; rfl, mark⟩

theorem Boundary.unwinds (b : Boundary full keep pending) :
    full.takeWhile (·.id != keep) = pending := by
  induction b with
  | install outer => cases outer <;> simp [markOf]
  | enter step fresh _ ih => simp [fresh, ih]

/-- Scheduling a lexical cleanup issues a fresh ID even after a nested
    scope has returned to an older mark. -/
theorem closeOnExit_enters (s : State) (before : Boundary s.closing keep pending)
    (saved : keep ≤ s.lastClose) (site : Surface.Site) (words : List String) (onSuccess : Bool) :
    let step := Close.mk (s.lastClose+1) words onSuccess site
    ∃ t, Surface.Frame.closeOnExit site words onSuccess s = .ok () t ∧
      t.lastClose = step.id ∧ Boundary t.closing keep (step :: pending) := by
  intro step
  exact ⟨_,rfl,rfl,.enter step (by change s.lastClose+1 ≠ keep; omega) before⟩

def unwindTo (site : Surface.Site) (steps : List Close) (target : String) : Compile Unit := do
  for step in steps do emitClose site step
  if target.isEmpty then emit site ["return","err"] else emit site ["jump",target]

/-- Inline refusal emits every pending pack and drop, then transfers
    control to the installed handler or the ordinary error exit. -/
theorem emitFailure_unwinds (s : State) (r : Rescue)
    (handler : s.recoveryLabel.getD ⟨s.failureLabel,0⟩ = ⟨r.target.getD s.failureLabel,keep⟩)
    (steps : Boundary s.closing keep r.closing) :
    Surface.Frame.emitFailure site s = unwindTo site r.closing (r.target.getD s.failureLabel) s := by
  let target := s.recoveryLabel.getD ⟨s.failureLabel,0⟩
  change unwindTo site (s.closing.takeWhile (·.id != target.keep)) target.label s = _
  unfold target
  rw [handler]
  dsimp only
  rw [steps.unwinds]

def closeActions (steps : List Close) (failing : Bool) : Compile Unit := do
  for step in steps do
    if failing || step.onSuccess then emitClose step.site step

private def closeUntil (steps : List Close) (keep : Nat) (failing : Bool) : Compile Unit := do
  for step in steps do
    if step.id == keep then break
    if failing || step.onSuccess then emitClose step.site step

private theorem Boundary.close (b : Boundary full keep pending) :
    closeUntil full keep failing = closeActions pending failing := by
  induction b with
  | install outer => cases outer <;> simp [closeUntil,closeActions,markOf,List.forIn_cons]
  | enter step fresh _ ih =>
    unfold closeUntil closeActions at *
    simp only [List.forIn_cons,beq_iff_eq,fresh,↓reduceIte,pure_bind] at ih ⊢
    split <;> simp only [bind_assoc,pure_bind,ih]

/-- A moved record is reassembled only on refusal. Both outcomes
    leave the actions of the enclosing scope pending. -/
theorem closeTo_unwinds (s : State) (b : Boundary s.closing keep pending) :
    Surface.Frame.closeTo keep failing s = closeActions pending failing s :=
  congrFun b.close s

private theorem Boundary.stopped (b : Boundary full keep pending)
    (same : markOf full = keep) : pending = [] := by
  cases b with
  | install => rfl
  | enter _ fresh _ => contradiction

/-- Fallthrough emits the pending success actions before restoring the
    enclosing scope. A completed transfer adds no fallthrough actions. -/
theorem scopedBody_closes (s t : State) (body : Compile Unit)
    (ran : body {s with scope := {},scopeNames := [],nested := true} = .ok () t)
    (b : Boundary t.closing s.mark pending) (ends : fallsThrough t = .ok fall t) :
    scopedBody body s = withScope (do body; if fall then closeActions pending false) s := by
  have act : (if t.mark != s.mark && fall then closeTo s.mark else pure ()) t =
      (if fall then closeActions pending false else pure ()) t := by
    cases fall
    · simp
    · by_cases eq : t.mark = s.mark
      · rw [b.stopped eq]
        simp [eq,closeActions]
      · simp [eq,closeTo_unwinds t b]
  simp only [scopedBody, withScope, Functor.map, EStateM.map, bind, EStateM.bind,
    get, getThe, MonadStateOf.get, EStateM.get,
    modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, ran, ends,
    show State.mark {s with scope := {},scopeNames := [],nested := true} = s.mark from rfl]
  rw [act]

end Vive.Compiler.Correspondence.Framed
