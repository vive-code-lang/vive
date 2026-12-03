-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.Result
import ViveProofs.Effects.Generation.Prepared

/-! The declared and principal types identified by the source-position
    theorem persist into the public result of elaborating the module.
    The ordinary solver can determine additional slots, for example
    from conversion hints. Successful elaboration includes every
    authored monomorphic declaration. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

open Vive.Core.Result (bind_ok)

def KeepsAnswers (work : Array Work) (env : TypeEnv) (templates : Headers.Templates) (f : CheckedFunction) :=
  ∀ i ty, Headers.Answer (Headers.specification work env templates) (Headers.declarations work) (f.decl.name.text, i) ty →
    (positions f)[i]? = some ty

theorem checkPrepared_positions (ok : checkPrepared units env ext pub = .ok out)
    (plans : Templates.collect units env pub = .ok templates)
    (recognized : Headers.Recognized (Headers.specification (workList units) env templates)
      (Headers.declarations (workList units))) (mem : f ∈ out.functions) (orig : Original f.decl.name.text) :
    KeepsAnswers (workList units) env templates f := by
  obtain ⟨ts, checker, u, z, collected, prep, solve, later, records, _⟩ := prepared_rows ok
  cases Except.ok.inj (plans.symm.trans collected)
  obtain ⟨before, installed, ans⟩ := Headers.prepared_inputs prep recognized
  have eq : before = u := (EStateM.Result.ok.inj (installed.symm.trans solve)).2
  rw [eq] at ans
  intro i ty spec
  have proposed := (ans _ _).mpr spec
  have retained := later.position (pos := (f.decl.name.text, i)) orig proposed
  exact (records f (Array.mem_toList.mpr mem)).atPosition i retained

private theorem emitted (ok : checkPrepared units env ext pub = .ok out) (mem : w ∈ workList units) :
    ∃ f ∈ out.functions, f.decl = w.decl ∧ f.path = w.path := by
  have kept := (ViveProofs.Effects.Generation.check_prepared ok).1.order
  have hit := kept.subset (List.mem_map.mpr ⟨w, Array.mem_toList.mpr mem, rfl⟩)
  obtain ⟨f, found, eq⟩ := List.mem_map.mp hit
  exact ⟨f, Array.mem_toList.mp found, (Prod.mk.inj eq).2, (Prod.mk.inj eq).1⟩

def Output (work : Array Work) (env : TypeEnv) (ts : Headers.Templates) (fs : Array CheckedFunction) :=
  ∀ w ∈ work, Original w.decl.name.text → ∃ f ∈ fs, f.decl = w.decl ∧ f.path = w.path ∧
    BodyResult env f ∧ KeepsAnswers work env ts f

/-- All authored declarations outside the reserved instance namespace
    have a checked function at their original source path. Each exact
    type fixed by private discovery appears in its final contract. -/
theorem checkPrepared_output (ok : checkPrepared units env ext pub = .ok out)
    (plans : Templates.collect units env pub = .ok templates)
    (recognized : Headers.Recognized (Headers.specification (workList units) env templates)
      (Headers.declarations (workList units))) : Output (workList units) env templates out.functions := by
  intro w mem orig
  obtain ⟨f, hit, decl, path⟩ := emitted ok mem
  have name : Original f.decl.name.text := by rw [decl]; exact orig
  exact ⟨f, hit, decl, path, checkPrepared_result ok hit name, checkPrepared_positions ok plans recognized hit name⟩

theorem checkProgram_output (ok : checkProgram units imports = .ok out) :
    ∃ env ts, environment units imports = .ok env ∧ Templates.collect units env {} = .ok ts ∧
      (Headers.Recognized (Headers.specification (workList units) env ts) (Headers.declarations (workList units)) →
       Output (workList units) env ts out.functions) := by
  obtain ⟨env, built, checked⟩ := bind_ok ok
  obtain ⟨ts, _, _, _, plan, _⟩ := prepared_rows checked
  exact ⟨env, ts, built, plan, checkPrepared_output checked plan⟩

end ViveProofs.Inference.Persistence
