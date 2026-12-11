-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Supply
import ViveProofs.Diagnostics.Editor.Lexical.Loaded
import ViveProofs.Inference.Origins.Lexical

/-! The direct editor frontend validates the loaded module graph and derives each checked use from its own lexical scope. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Vive.Surface (ModuleGraph Frontend CheckedFunction)
open ViveProofs.Inference

theorem documents (load_ : Returned (ModuleGraph.load path original tab standalone saved) u graph v) :
    Effects.Link.Documents graph := by
  obtain ⟨h⟩ := Lexical.loaded load_
  refine ⟨h.closure.names,?_⟩
  intro u hit
  obtain ⟨i⟩ := h.closure.sources u hit
  exact ⟨_,ViveProofs.Parser.Modules.readGraphUnit_iff.mp i.parsed⟩

theorem of_graph (run : Returned (Vive.Surface.Program.ofGraph g opts session) u prog v) :
    ∃ catalog, Frontend.admit g catalog opts.toOptions = .ok prog.toFrontend := by
  unfold Vive.Surface.Program.ofGraph at run
  obtain ⟨_,_,_,run⟩ := Returned.then_.mp run
  dsimp only at run
  split at run <;> obtain ⟨cat,_,_,run⟩ := Returned.then_.mp run
  all_goals
    obtain ⟨f,ok,run⟩ := Returned.before.mp run
    obtain ⟨_,_,_,run⟩ := Returned.then_.mp run
    split at run
    · cases (Returned.given.mp run).1
      exact ⟨cat,ok⟩
    · obtain ⟨_,bad,_⟩ := Returned.before.mp run
      cases bad

theorem mixed_admitted (source : Vive.Source.frameGraph graph = .ok (file,entry,some f)) :
    Frontend.admit (Vive.Source.valueCalls graph).1 = .ok f := by
  unfold Vive.Source.frameGraph at source
  dsimp only at source
  split at source
  · generalize eq : Vive.Source.valueCalls graph = pair at *
    obtain ⟨g,ts⟩ := pair
    simp only [pure_bind] at source
    obtain ⟨_,made,source⟩ := Result.bind_ok source
    obtain ⟨_,_,source⟩ := Result.bind_ok source
    cases Except.ok.inj source
    exact made
  · cases source

theorem loaded_lexical (load_ : Returned (ModuleGraph.load path original tab standalone saved) u g v)
    (run : Returned (Vive.Surface.Program.ofGraph g opts) v prog w) (member : fn ∈ prog.checked.functions) :
    Origins.Lexical fn := by
  obtain ⟨_,accepted⟩ := of_graph run
  exact Origins.frontend_lexical (documents load_) accepted member

def Bound.source (b : Bound d worker pos sym) :=
  ∃ fn, worker.decl.value = .function fn ∧ Origins.Source (Origins.written fn) fn (b.line,b.column) b.token

theorem Bound.lexical (b : Bound d worker pos sym) (worker_ : Origins.Lexical worker) : b.source :=
  let ⟨fn,shape,all⟩ := worker_
  ⟨fn,shape,all _ _ b.binding⟩

open Lean (toJson)
open State (Observed)

/-- The actual go-to-definition message for a scalar index produced
    by the loader writes the selected lexical binder's location. -/
theorem lexical_definition (seen : Observed input out x) (msg : x.message = .request rid method params)
    (who : Requested x.server (toJson params) file pos) (picked : Selection file.index pos sym r)
    (graph : Returned (load d tab) u g t) (idx : Returned (surface d g provider) t file.index v)
    (tracked : (file.index.uses[picked.source.area.start]?).isSome) :
    ∃ prog fn, Returned (Vive.Surface.Program.ofGraph g {providers := provider.toList}) t prog v ∧ owned prog fn ∧
      ∃ b : Bound d fn picked.source.area.start sym, b.source ∧
        Returned (State.answer out rid (toJson (d.atToken b.token))) x.received () x.sent := by
  obtain ⟨prog,fn,admit_,owner,b,sent⟩ := scalar_definition seen msg who picked idx tracked
  exact ⟨prog,fn,admit_,owner,b,b.lexical (loaded_lexical graph admit_ owner.1),sent⟩

end Navigation

end ViveProofs.Diagnostics.Editor
