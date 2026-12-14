-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Direct
import ViveProofs.Typing.Producer.Templates

/-! Ground the key operations of the embedded library once, before specializing its recipes. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open ViveProofs.Typing.Producer
open Diagnostics.KeySources (files worker helper spelling target Derived)

instance : Decidable (Visible d name) := by unfold Visible; infer_instance

/-- Hash specialization can replace the first formal's type. The
    selected pipeline has no raw comparison depending on that type. -/
def Template (d : Proc) := Working.Registered d ∧ CommandsOf (fun n => d.name ≠ "structural_hash_pipeline" ∧ Visible d n) d

instance : Decidable (Template d) := by unfold Template CommandsOf; infer_instance

def Library := ∀ parsed, Vive.Frontend.fromFiles files = .ok parsed → ∀ d ∈ parsed.program.procs, Template d ∧ Templates.Header d

theorem Library.headers (_lib : Library) : Templates.Library := Templates.supplied

def read : Result (PLift Library) :=
  match h : Vive.Frontend.fromFiles files with
  | .error e => .error e
  | .ok p =>
    if known : ∀ d ∈ p.program.procs, Template d ∧ Templates.Header d then
      .ok ⟨fun _ eq => Except.ok.inj (h.symm.trans eq) ▸ known⟩
    else .error "expected concrete structural key templates with resolved operations"

private theorem renamed (ok : Ground w line.words) : Ground w (Keys.renameCall symbols line).words := by
  unfold Keys.renameCall
  split
  · apply Ground.plain
    simp [Line.words,Vive.Source.Instruction.words,heads]
  exact ok

private theorem helper_ (ok : Template d) : PreparedKeys (helper rename_ d) := by
  refine ⟨?_,ok.1⟩
  intro line mem
  obtain ⟨src,seen,rfl⟩ := Array.mem_map.mp mem
  refine renamed ((ok.2 _ seen).mono ?_)
  intro n held
  apply visible_iff.mpr
  change (n,Ty.word) ∈ layout d
  exact visible_iff.mp held.2

private theorem worker_ (ok : Template d) (id_ : d.name = spelling kind ty) : PreparedKeys (worker name h kind ty d) := by
  refine ⟨?_,?_⟩
  case refine_2 =>
    simp only [Working.Registered,worker]
    split <;> try exact ok.1
    have reg := ok.1
    unfold Working.Registered at reg
    cases args : d.args <;> rw [args] at reg <;> exact reg
  intro line mem
  obtain ⟨src,seen,rfl⟩ := Array.mem_map.mp mem
  refine renamed ((ok.2 _ seen).mono ?_)
  rintro n ⟨ordinary_,known⟩
  have plain : (kind == .hashRef) = false := by
    cases spec : kind == .hashRef
    · rfl
    exact (ordinary_ (by simpa [spelling,spec] using id_)).elim
  apply visible_iff.mpr
  simp only [layout,worker,plain,Bool.false_eq_true,↓reduceIte]
  exact visible_iff.mp known

private theorem derived (ok : ∀ d ∈ lib.procs, Template d) (h : Derived lib rs name helpers req d) : PreparedKeys d := by
  cases h with
  | owned => exact owned _ _ _ _
  | integer => exact integer_worker _ _ _
  | record => exact record_worker _ _ _ _
  | template _ _ found =>
    have pick := List.find?_some found
    exact worker_ (ok _ (List.mem_of_find?_eq_some found)) (eq_of_beq pick)

theorem generated (h : Keys.generate records req name helpers = .ok workers) (member : d ∈ workers)
    (sources : req = [] ∨ Library) : PreparedKeys d := by
  rcases sources with rfl|sources
  · change Except.ok [] = .ok workers at h
    cases h; contradiction
  have valid : ∀ d ∈ Diagnostics.KeySources.captured.procs, Template d := by
    intro _ mem
    obtain ⟨lib,parsed,d,hit,rfl⟩ := Diagnostics.KeySources.recipeOrigin mem
    obtain ⟨ok,headers⟩ := sources lib parsed d hit
    rw [Templates.recipe_eq headers]
    exact ok
  rcases (Diagnostics.KeySources.generated h).member member with ⟨_,_,recipe⟩|⟨d,src,rfl⟩
  · exact derived valid recipe
  exact helper_ (valid d src)

end ViveProofs.Execution.Specialization
