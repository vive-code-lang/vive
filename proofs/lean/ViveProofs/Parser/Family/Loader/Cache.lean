-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Binding
import ViveProofs.Parser.Family.Scope.Order

/-! Every cached frame comes from the last successful header read for
    its file, under that file's bindings in the loader's source plan. -/
namespace ViveProofs.Parser.Family.Loader
open Vive.Source
open Vive.Core.Result (bind_ok)
open Vive.Surface.Frame (Callables)
open Scope (Last Prefer)
open Std (HashMap)

abbrev Frames := HashMap String FrameSource

def callers (f : Files) (focus : Option String) (seed : Callables) :=
  let includeAll := !f.owners.isEmpty || f.texts.length > 1 || !seed.own.isEmpty
  f.texts.filterMap fun (file,src) =>
    if includeAll || focus == some file || needsFrameImports src then some file else none

def Candidate (plan : HeaderPlan) (key : String) (i : ExpandedSource) (p : FrameSource) :=
  i.file = key ∧ i.headers false (plan.bindings key) = .ok p

def Cached (plan : HeaderPlan) (cache : Frames) :=
  ∀ key p, cache[key]? = some p → ∃ i ∈ plan.sources, Candidate plan key i p

private theorem insert {plan : HeaderPlan} {i : ExpandedSource}
    (read : i.headers false (plan.bindings i.file) = .ok frame) (cache : Frames) :
    (cache.insert i.file frame)[key]? = some p ↔ Prefer (Candidate plan key i) (cache[key]? = some ·) p := by
  by_cases self : i.file = key
  · subst key
    simp [Candidate,Prefer,Scope.Empty,read]
  · simp [Candidate,Prefer,Scope.Empty,self,HashMap.getElem?_insert]

theorem prepared {files : Files} {plan : HeaderPlan}
    (built : files.readProviders seed symbol plan.sources plan.bindings = .ok providers) :
    providers.preparedFrames[key]? = some p ↔ Last (Candidate plan key) plan.sources p := by
  unfold Files.readProviders at built
  have run := Scope.foldM (pick := Candidate plan key)
    (lookup := fun s v => s.preparedFrames[key]? = some v) (v := p) (by
      intro before i after_ step v
      dsimp only at step
      obtain ⟨frame,read,step⟩ := bind_ok step
      repeat' obtain ⟨_,_,step⟩ := bind_ok step
      cases Except.ok.inj step
      exact insert read before.preparedFrames) built
  exact run.trans (Scope.Search.no_initial (by simp [Scope.Empty]))

theorem completed {files : Files} {plan : HeaderPlan}
    (built : files.readProviders seed symbol plan.sources plan.bindings = .ok providers) :
    Cached plan providers.preparedFrames :=
  fun _ _ hit => ((prepared built).mp hit).hit

theorem bound {start : Files}
    (bind_ : start.bindFrameImports focus seed symbol types codes templates retain = .ok result) :
    ∃ f, start.bindFileNames symbol = .ok f ∧
      ((callers f focus seed = [] ∧ result = f) ∨
       (callers f focus seed ≠ [] ∧ ∃ plan, f.planHeaders (callers f focus seed) templates codes types symbol = .ok plan ∧
          Cached plan result.preparedFrames ∧
          ∃ (p : HeaderProviders) (files : Files), result.frameImports = p.imports files plan seed symbol)) := by
  unfold Files.bindFrameImports at bind_
  obtain ⟨linked,names,h⟩ := bind_ok bind_
  unfold Files.bindHeaders at h
  refine ⟨linked,names,?_⟩
  dsimp only at h
  split at h
  · rename_i no
    change (callers linked focus seed).isEmpty = true at no
    exact .inl ⟨List.isEmpty_iff.mp no,(Except.ok.inj h).symm⟩
  · rename_i any_
    change ¬(callers linked focus seed).isEmpty = true at any_
    obtain ⟨_,_,h⟩ := bind_ok h
    obtain ⟨plan,planned,h⟩ := bind_ok h
    obtain ⟨p,read,h⟩ := bind_ok h
    obtain ⟨_,_,h⟩ := bind_ok h
    obtain ⟨_,_,h⟩ := bind_ok h
    cases Except.ok.inj h
    exact .inr ⟨mt List.isEmpty_iff.mpr any_,plan,planned,completed (providers := p) read,_,_,rfl⟩

end ViveProofs.Parser.Family.Loader
