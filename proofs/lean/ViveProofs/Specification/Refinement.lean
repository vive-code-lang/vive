-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Providers
import ViveProofs.Surface

/-! A property proved about every behavior of the expanded source with an
abstract provider can be used with a linked graph and a concrete provider.
The two hosts may keep different private representations. -/

namespace ViveProofs.Specification

open Vive.Core Vive.Core.Reference
open Vive.Compiler.Correspondence
open ViveProofs.Surface

variable {σ τ α : Type} {impl : Provider.Oracle σ} {model : Provider.Oracle τ}
  {related : σ → τ → Prop}

/-- The observable part of a host is chosen by the caller of the theorem. -/
def project (view : σ → α) (e : Event σ) : Event α :=
  ⟨e.action, e.after, view e.provider⟩

private theorem path_model (sim : Providers.Implements impl model related)
    (see : σ → α) (view : τ → α) (agree : ∀ s t, related s t → see s = view t)
    (hosts : related s t) (ran : Path graph policy impl first s events last s') :
    ∃ spec t', Path graph policy model first t spec last t' ∧
      events.map (project see) = spec.map (project view) ∧ related s' t' := by
  induction ran generalizing t with
  | nil => exact ⟨[], t, .nil, rfl, hosts⟩
  | step first _ ih =>
    obtain ⟨_, matched, mid⟩ := sim.step hosts first
    obtain ⟨_, _, rest, same, final⟩ := ih mid
    refine ⟨_, _, .step matched rest, ?_, final⟩
    unfold record
    split
    · simp only [List.map_cons, project, agree _ _ mid, same]
    · exact same

variable {v : Selection.Validation src linked graph named root}

/-- Every finite trace of the deployed Reference graph is allowed by the
    source with the specified provider. Observations include actions, slots,
    saved caller data, memory and the projected host state after each action.
    The trace can end mid-call. The final hosts are related even then. -/
theorem trace_refinement (translation : Whole.Certificate catalog v)
    (sim : Providers.Implements impl model related) (hosts : related s t)
    (see : σ → α) (view : τ → α) (agree : ∀ s t, related s t → see s = view t)
    (ran : Traces graph root policy impl args m s events last s') :
    ∃ spec t', Traces translation.meaning root policy model args m t spec last t' ∧
      events.map (project see) = spec.map (project view) ∧ related s' t' := by
  obtain ⟨proc, next, resolved, path, final⟩ := (trace_iff translation).mpr ran
  obtain ⟨_, _, simulated, same, after⟩ := path_model sim see view agree hosts path
  exact ⟨_, _, ⟨proc, next, resolved, simulated, final⟩, same, after⟩

/-- Ordinary success and refusal carry their exit bit and slots. Faults
    expose the post-unwind memory, with location details erased. -/
def Completed (graph : Checked) (root : String) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (args : Slots) (m : Memory) (host : σ) (result : Option (Bool × Slots)) (n : Memory) (last : σ) : Prop :=
  ∃ proc stop, graph.findProc? root = some proc ∧
    Provider.Execution graph policy oracle (Machine.frame proc args) [] m host stop n last ∧
    Link.outcome stop = result

theorem completed_iff (translation : Whole.Certificate catalog v) :
    Completed translation.meaning root policy model args m host result n last ↔
      Completed graph root policy model args m host result n last := by
  obtain ⟨a, b, left, right, _⟩ := translation.forward.lookup root translation.forward.rootMem
  simp only [Completed, left, right, Option.some.injEq, exists_and_left]
  simpa using (translation.run (oracle := model) (args := args) (m := m) (start := host)
    (final := n) (host := last) (out := result) left right)

theorem completed_refinement (translation : Whole.Certificate catalog v)
    (sim : Providers.Implements impl model related) (hosts : related s t)
    (ran : Completed graph root policy impl args m s result n s') :
    ∃ t', Completed translation.meaning root policy model args m t result n t' ∧ related s' t' := by
  obtain ⟨proc, stop, found, exec, observed⟩ := (completed_iff translation).mpr ran
  obtain ⟨_, matched, states⟩ := sim.execution hosts exec
  exact ⟨_, ⟨proc, stop, found, matched, observed⟩, states⟩

end ViveProofs.Specification
