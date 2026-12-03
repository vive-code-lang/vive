-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Project

/-! A project index comes from a package that owns the selected document or from a package input error. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

def dependencies (p : Project) (spec : PackageInput) :=
  spec.dependencies.filterMap fun id => p.images[id]?.bind Except.toOption

inductive Assignment (p : Project) (doc : Document) : Index → Prop
  | error (member : spec ∈ p.packages) (image : p.images[spec.request.identity]? = some (.error e))
      (under : doc.path.startsWith (spec.request.directory ++ "/")) : Assignment p doc {doc,error := some e}
  | source (member : spec ∈ p.packages) (image : p.images[spec.request.identity]? = some (.ok img))
      (ok : img.admitted = some a) (owns : img.docs.toList.any (·.2.path == doc.path)) :
      Assignment p doc (Project.index doc spec img (dependencies p spec) a)

private abbrev Choice := MProd (Option (Option Index)) Unit

private def Good (p : Project) (doc : Document) (pair : Choice) := ∀ i, pair.fst = some (some i) → Assignment p doc i

private theorem choice {f : α → Choice → Id (ForInStep Choice)} {xs : List α}
    (stay : ∀ a ∈ xs, ∀ s, Good p doc (f a s).run.value) (seed : Good p doc start) :
    Good p doc (forIn xs start f).run := by
  induction xs generalizing start with
  | nil => exact seed
  | cons a xs ih =>
    have eq := stay a List.mem_cons_self start
    rw [List.forIn_cons]
    cases r : f a start with
    | done s => rw [r] at eq; exact eq
    | yield s => rw [r] at eq; exact ih (fun x h => stay x (List.mem_cons_of_mem _ h)) eq

theorem assigned {p : Project} (hit : p.index? doc = some i) : Assignment p doc i := by
  unfold Project.index? at hit
  simp only [Id.run,bind,pure,Id.instMonad] at hit
  generalize output : (forIn p.packages _ _ : Id Choice) = pair at hit
  have good : Good p doc pair := by
    rw [←output,←Array.forIn_toList]
    apply choice
    · intro spec mem previous
      have inp := Array.mem_toList.mp mem
      simp only [Id.run]
      cases image : p.images[spec.request.identity]? with
      | none => simp [Good,ForInStep.value]
      | some state =>
        cases state with
        | error e =>
          dsimp only
          split
          · rename_i yes
            simpa [Good,ForInStep.value] using Assignment.error inp image yes
          · simp [Good,ForInStep.value]
        | ok img =>
          dsimp only
          cases ok : img.admitted with
          | none => simp [Good,ForInStep.value]
          | some a =>
            dsimp only
            split
            · rename_i yes
              simpa [Good,ForInStep.value,dependencies] using Assignment.source inp image ok yes
            · simp [Good,ForInStep.value]
    · simp [Good]
  cases h : pair.fst <;> simp [h] at hit
  exact good i (h.trans (congrArg some hit))


end State

end ViveProofs.Diagnostics.Editor
