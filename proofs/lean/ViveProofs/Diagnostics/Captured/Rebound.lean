-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FileNames
import ViveProofs.Diagnostics.Captured.Targets

namespace ViveProofs.Diagnostics.Captured
open Vive.Source (statement Instruction FileNames)
open Vive.Source.Targets
open Vive.Core (Result)

private def total (f : String → Result String) : String → Id String :=
  fun k => pure ((f k).toOption.getD k)

private def assign [Monad m] (f : String → m String) (i : Nat) (xs : Array String) : m (ForInStep (Array String)) := do
  let some v := xs[i]? | return .yield xs
  return .yield (xs.set! i (← f v))

private theorem finish {indices : List Nat} {f : String → Result String} (ok : forIn indices xs (assign f) = .ok out) :
    (forIn indices xs (assign (total f))).run = out := by
  induction indices generalizing xs with
  | nil => cases ok; rfl
  | cons i rest ih =>
    rw [List.forIn_cons] at ok ⊢
    unfold assign at ok ⊢
    cases cell : xs[i]? with
    | none => simp only [cell] at ok; exact ih ok
    | some v =>
      simp only [cell] at ok
      rcases step : f v with err|w
      · simp [step,bind,Except.bind] at ok
      · simp only [step,total,Except.toOption,Option.getD] at ok ⊢
        exact ih ok

private theorem resolved_application {f : String → Result String} (ok : mapApplications ws f = .ok out) :
    ∃ g : String → Id String, (mapApplications ws g).run = out := by
  refine ⟨total f,?_⟩
  unfold mapApplications at ok ⊢
  cases src : statement ws with
  | mk label body =>
    simp only [src] at ok
    dsimp only at ok ⊢
    split at ok
    · rename_i h
      cases ok
      simp [h,Id.run]
    · rename_i h
      simp only [h,↓reduceIte]
      simp only [pure_bind] at ok
      obtain ⟨after,run,done⟩ := Result.bind_ok ok
      replace done := Except.ok.inj done; subst out
      have eq := finish (f := f) (indices := indices body) (xs := body.toArray) run
      exact congrArg (fun (arr : Array String) => (label.map (· ++ ":")).toList ++ arr.toList) eq

/-- Apply a total renaming to either a complete source operand or a checked call. -/
def rebind (g : String → Id String) (site : Vive.Source.Line) : Vive.Source.Line :=
  {site with content := match site.content with
    | .text ws => .text (mapApplications ws g).run
    | other => (mapInstruction other g).run}

/-- After successful resolution, every selected row has a pure renaming witness. -/
theorem rebound (linked : FileNames.bindLine calls site resolve = .ok out) :
    ∃ g, rebind g site = out := by
  unfold FileNames.bindLine at linked
  cases kind : site.content with
  | text ws =>
    simp only [kind] at linked
    obtain ⟨target,ok,eq⟩ := Result.bind_ok linked
    obtain ⟨g,same⟩ := resolved_application ok
    refine ⟨g,?_⟩
    simpa [rebind,kind,same,pure,Except.pure] using eq
  | invoke c | supplied c =>
    simp only [kind,mapInstruction] at linked
    obtain ⟨t,mapped,eq⟩ := Result.bind_ok linked
    obtain ⟨v,_,done⟩ := Result.bind_ok mapped
    replace done := Except.ok.inj done
    subst t
    refine ⟨fun _ => pure v,?_⟩
    simpa [rebind,kind,mapInstruction,Id.run,pure,Except.pure,Id.instMonad] using eq

theorem rebind_same (site : Vive.Source.Line) (g) : Same site.words (rebind g site).words := by
  unfold rebind
  simp only [Vive.Source.Line.words]
  cases site.content with
  | text ws => exact application ws g
  | invoke c => exact instruction (.invoke c) g
  | supplied c => exact instruction (.supplied c) g

end ViveProofs.Diagnostics.Captured
