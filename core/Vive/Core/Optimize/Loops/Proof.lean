-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Continuation
import Vive.Core.Reference.Machine

namespace Vive.Core.Loops

open Reference Reference.Machine

/-- A finite prefix of the actual reference interpreter. Intermediate states
    include the call stack, owning slots, external byte regions and receipts. -/
inductive ReferencePath (program : Checked) (policy : RunPolicy) : Nat → Next → Next → Prop where
  | refl (s : Next) : ReferencePath program policy 0 s s
  | step (one : advance program policy f stack mem = .ok next)
      (rest : ReferencePath program policy n next finish) :
      ReferencePath program policy (n + 1) (.next f stack mem) finish

theorem ReferencePath.append (first : ReferencePath program policy n begin middle)
    (last : ReferencePath program policy m middle finish) :
    ReferencePath program policy (n + m) begin finish := by
  induction first with
  | refl => simpa using last
  | step one _ ih =>
    simpa only [Nat.succ_add] using ReferencePath.step one (ih last)

/-- Continue from exactly the state delivered by a region, including a
    terminal refusal or a fully unwound fault. -/
def resume (program : Checked) (policy : RunPolicy) (fuel : Nat) :
    Next → Result (Stop × Memory)
  | .next frame stack mem => exec program policy fuel frame stack mem
  | .stop outcome mem => .ok (outcome, mem)

theorem ReferencePath.resume_eq (path : ReferencePath program policy n begin finish) (fuel : Nat) :
    resume program policy (n + fuel) begin = resume program policy fuel finish := by
  induction path with
  | refl => simp
  | @step frame stack mem next n finish one _ ih =>
    rw [Nat.succ_add, resume, exec, one]
    cases next <;> exact ih

/-- A scalar lap either reaches the next lap or takes an original side exit. -/
inductive Turn (σ : Type) where
  | again (state : σ)
  | leave (state : σ)

def Turn.state : Turn σ → σ
  | .again s | .leave s => s

namespace Batch

def run (lap : σ → α → Turn σ) : List α → σ → Turn σ
  | [], s => .again s
  | x :: xs, s => match lap s x with
    | .again next => run lap xs next
    | .leave exit => .leave exit

/-- Prepare every lane from the chunk-entry snapshot. A failed preparation
    falls through to the source laps before the group has published any write. -/
def validateOrReplay (prepare : α → Option β) (publish : σ → β → σ)
    (lap : σ → α → Turn σ) (lanes : List α) (entry : σ) : Turn σ :=
  match lanes.mapM prepare with
  | none => run lap lanes entry
  | some prepared => .again (prepared.foldl publish entry)

private theorem prepared_eq (prepare : α → Option β) (publish : σ → β → σ)
    (lap : σ → α → Turn σ) (invariant : σ → Prop)
    (valid : ∀ s x v, invariant s → prepare x = some v →
      lap s x = .again (publish s v) ∧ invariant (publish s v))
    (ready : lanes.mapM prepare = some prepared) (holds : invariant entry) :
    run lap lanes entry = .again (prepared.foldl publish entry) := by
  induction lanes generalizing prepared entry with
  | nil =>
    change some [] = some prepared at ready
    cases ready
    rfl
  | cons x xs ih =>
    cases hv : prepare x with
    | none => simp [List.mapM_cons, hv, bind, Option.bind] at ready
    | some v =>
      cases hr : xs.mapM prepare with
      | none => simp [List.mapM_cons, hv, hr, bind, Option.bind] at ready
      | some vs =>
        simp [List.mapM_cons, hv, hr, bind, Option.bind, pure] at ready
        subst prepared
        obtain ⟨same, next⟩ := valid entry x v holds hv
        simp only [run, same, List.foldl_cons]
        exact ih hr next

/-- A prepared lane must equal its source lap in every state reachable after
    earlier publications. This is where an alias or an observable call can
    defeat speculation even when all index ranges fit. -/
theorem validateOrReplay_eq (prepare : α → Option β) (publish : σ → β → σ)
    (lap : σ → α → Turn σ) (invariant : σ → Prop)
    (valid : ∀ s x v, invariant s → prepare x = some v →
      lap s x = .again (publish s v) ∧ invariant (publish s v))
    (holds : invariant entry) (lanes : List α) :
    validateOrReplay prepare publish lap lanes entry = run lap lanes entry := by
  unfold validateOrReplay
  split
  · rfl
  · exact (prepared_eq prepare publish lap invariant valid ‹_› holds).symm

theorem run_path (lap : Next → α → Turn Next)
    (checked : ∀ s x, ∃ n, ReferencePath program policy n s (lap s x).state)
    (lanes : List α) (entry : Next) :
    ∃ n, ReferencePath program policy n entry (run lap lanes entry).state := by
  induction lanes generalizing entry with
  | nil => exact ⟨0, .refl _⟩
  | cons x xs ih =>
    obtain ⟨n, path⟩ := checked entry x
    cases took : lap entry x with
    | again next =>
      obtain ⟨m, suffix⟩ := ih next
      rw [took] at path
      simpa only [run, took, Turn.state] using
        Exists.intro (n + m) (path.append suffix)
    | leave exit =>
      rw [took] at path
      simpa only [run, took, Turn.state] using Exists.intro n path

end Batch
end Vive.Core.Loops
