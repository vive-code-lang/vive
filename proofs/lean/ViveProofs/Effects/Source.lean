-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Generation.Prepared
import ViveProofs.Effects.Results

namespace ViveProofs.Effects
open Vive.Surface Vive.Surface.Elaboration

def Grants (env : TypeEnv) (n : String) := ∃ sig, env.signatures[n]? = some sig ∧ "spawn" ∈ sig.effects

def Absent (m : CheckedModule) (n : String) := ∀ f ∈ m.functions, f.decl.name.text ≠ n

/-- An entering signature supplies an external requirement when the
    module has no declaration of its own under the same name. -/
def Imported (env : TypeEnv) (m : CheckedModule) (n : String) :=
  Absent m n ∧ Grants env n

/-- The intrinsic sources of spawn authority in a resolved module. -/
def SourceRoot (env : TypeEnv) (m : CheckedModule) (n : String) :=
  Imported env m n ∨ ∃ f ∈ m.functions, f.decl.name.text = n ∧ (Generation.LocalScope f ∨ Declared f)

private theorem installed (fn : FunctionDecl) (source : f.decl.value = .function fn) :
    Grants (installSignature env f) f.decl.name.text ↔ Declared f := by
  unfold Grants Declared
  cases anno : fn.effects <;> simp [Vive.Surface.Effects.annotation,installSignature,source,anno]

private theorem other (apart : f.decl.name.text ≠ n) :
    (installSignature env f).signatures[n]? = env.signatures[n]? := by
  unfold installSignature
  split <;> simp [Std.HashMap.getElem?_insert,apart]

private theorem untouched (fs : List CheckedFunction) (apart : ∀ f ∈ fs, f.decl.name.text ≠ n) :
    (fs.foldl installSignature env).signatures[n]? = env.signatures[n]? := by
  induction fs generalizing env with
  | nil => rfl
  | cons f fs ih =>
    rw [List.foldl_cons,ih (fun x mem => apart x (.tail _ mem)),other (apart _ (.head _))]

theorem incoming (ok : checkPrepared units env ext pub = .ok m) (absent : Absent m n) :
    m.types.signatures[n]? = env.signatures[n]? := by
  rw [(Generation.check_prepared ok).2]
  change (m.functions.foldl installSignature env).signatures[n]? = _
  rw [← Array.foldl_toList]
  apply untouched
  simpa [Absent] using absent

private theorem installed_source (fs : List CheckedFunction) (forms : ∀ f ∈ fs, Generation.Seeded f)
    (has : Grants (fs.foldl installSignature env) n) :
    ((∀ f ∈ fs, f.decl.name.text ≠ n) ∧ Grants env n) ∨ ∃ f ∈ fs, f.decl.name.text = n ∧ Declared f := by
  induction fs generalizing env with
  | nil => exact .inl ⟨by simp,has⟩
  | cons f fs ih =>
    obtain ⟨apart,given⟩ | ⟨g,mem,name,bound⟩ := ih (fun a m => forms a (.tail _ m)) has
    · by_cases same : f.decl.name.text = n
      · subst n
        obtain ⟨fn,shape⟩ := (forms f (.head _)).function
        exact .inr ⟨f,.head _,rfl,(installed fn shape).mp given⟩
      · left
        refine ⟨by simpa [same] using apart,?_⟩
        simpa only [Grants,other same] using given
    · exact .inr ⟨g,.tail _ mem,name,bound⟩

theorem direct_lexical (ok : checkPrepared units env ext pub = .ok m) (n) :
    Direct m n ↔ SourceRoot env m n := by
  obtain ⟨group,types⟩ := Generation.check_prepared ok
  have table : m.types = m.functions.toList.foldl installSignature env := by
    rw [Array.foldl_toList]
    exact types
  constructor
  · rintro (sig | ⟨f,mem,name,root⟩)
    · change Grants m.types n at sig
      rw [table] at sig
      rcases installed_source _ (by simpa using group.seeded) sig with ⟨apart,given⟩ | ⟨f,mem,name,bound⟩
      · exact .inl ⟨by simpa [Absent] using apart,given⟩
      · exact .inr ⟨f,Array.mem_toList.mp mem,name,.inr bound⟩
    · exact .inr ⟨f,mem,name,root.imp_left (group.seeded f mem).task.mp⟩
  · rintro (⟨apart,given⟩ | ⟨f,mem,name,root⟩)
    · left
      rw [table,untouched _ (by simpa [Absent] using apart)]
      exact given
    · exact .inr ⟨f,mem,name,root.imp_left (group.seeded f mem).task.mpr⟩

/-- A finite checked call path leads to a lexical task scope, a declared
    grant, or a signature supplied by the entering environment. -/
def SourceRequired (env : TypeEnv) (m : CheckedModule) (name : String) :=
  ∃ root, Path m name root ∧ SourceRoot env m root

theorem required_lexical (ok : checkPrepared units env ext pub = .ok m) (n) :
    Required m n ↔ SourceRequired env m n := by
  simp only [SourceRequired,required_iff,direct_lexical ok]

def UsesSpawn (env : TypeEnv) (m : CheckedModule) (f : CheckedFunction) :=
  Generation.LocalScope f ∨ ∃ n ∈ f.calls, SourceRequired env m n

theorem body_lexical (ok : checkPrepared units env ext pub = .ok m) (mem : f ∈ m.functions) :
    BodyRequires m f ↔ UsesSpawn env m f := by
  have local_ := ((Generation.check_prepared ok).1.seeded f mem).task
  simp only [BodyRequires,UsesSpawn,local_,required_lexical ok]

/-- Exact acceptance condition of the effect phase after production elaboration. -/
theorem check_lexical (ok : checkPrepared units env ext pub = .ok m) :
    (Vive.Surface.Effects.check m pub).isOk ↔ ∀ f ∈ m.functions,
      (SourceRequired env m f.decl.name.text → Bounded pub f → Declared f) ∧ (Limited f → ¬UsesSpawn env m f) := by
  constructor
  · intro accept f mem
    exact ⟨fun req => (check_iff.mp accept f mem ((required_lexical ok _).mpr req)).1,
      fun limit req => implementation accept mem limit ((body_lexical ok mem).mpr req)⟩
  · intro fits
    apply check_iff.mpr
    intro f mem req
    exact ⟨(fits f mem).1 ((required_lexical ok _).mp req),fun limit need => (fits f mem).2 limit ((body_lexical ok mem).mp need)⟩

end ViveProofs.Effects
