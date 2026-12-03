-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Address
import ViveProofs.Inference.Discovery.Principal

/-! A ground header lists the nominal types of its ordered parameters
    and its result. Resolving this header by source position agrees
    with reading the preparation cells of any realizing assignment. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

structure Ground where
  params : List (String × Ty)
  result : Ty

def ground (ρ : Family) (key : String) (p : Plan) : Ground :=
  ⟨p.inputs.zipIdx.map (fun x => (x.1.1.text, ρ (key, x.2))), ρ (key, p.inputs.length)⟩

def read (σ : Assignment) (f : Signature) : Ground :=
  ⟨f.params.toList.map (fun p => (p.1.text, σ p.2.1)), σ f.result⟩

def lexical (g : Ground) : Discovery.Names :=
  g.params.foldl (fun ns p => Discovery.bindName ns p.1 p.2) (fun _ => none)

def types (g : Ground) := g.params.map Prod.snd

theorem read_types (σ : Assignment) (f : Signature) : types (read σ f) = Discovery.actualTypes σ f := by
  simp [types, read, Discovery.actualTypes, List.map_map, Function.comp_def]

theorem read_lexical (σ : Assignment) (f : Signature) : lexical (read σ f) = Discovery.formals f σ := by
  simp [lexical, read, Discovery.formals, List.foldl_map]

theorem ref_param (sig : Signature) (i : Nat) (b : i < sig.params.size) :
    (refs sig)[i]? = some sig.params[i].2.1 := by
  have h : i < (vars sig.params.toList).length := by simpa [vars] using b
  rw [refs, List.getElem?_append_left h]
  simp [vars, b]

theorem ref_result (sig : Signature) : (refs sig)[sig.params.size]? = some sig.result := by
  rw [refs, List.getElem?_append_right (by simp [vars])]
  simp [vars]

theorem reference_param (found : q.signatures[key]? = some sig) (i : Nat) (b : i < sig.params.size) :
    reference q (key, i) = some sig.params[i].2.1 := by
  simp only [reference, found, Option.bind_some]
  exact ref_param sig i b

theorem reference_result (found : q.signatures[key]? = some sig) :
    reference q (key, sig.params.size) = some sig.result := by
  simp [reference, found, ref_result]

theorem Realizes.read (same : Realizes q σ ρ) (found : q.signatures[key]? = some sig) :
    Headers.read σ sig = ground ρ key (layout q.store sig) := by
  unfold Headers.read ground layout
  simp only [List.length_map, Array.length_toList]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i l r
      have b : i < sig.params.size := by simpa using l
      have e := same _ _ (reference_param found i b)
      simp [describe, e]
  · exact same _ _ (reference_result found)

abbrev Environment := String → Option Ground

def assignment (plans : Index) (ρ : Family) : Environment := fun name => (plans name).map (ground ρ name)

def values (q : Problem) (σ : Assignment) : Environment := fun key => q.signatures[key]?.map (read σ)

theorem Realizes.values (same : Realizes q σ ρ) : Headers.values q σ = assignment (index q) ρ := by
  funext name
  unfold Headers.values assignment index
  cases e : q.signatures[name]? with
  | none => rfl
  | some f => simp [same.read e]

theorem Catalog.headers (h : Catalog q) : Discovery.Headers q.store.size (Discovery.language (PrivateInputs.context q)) := by
  intro name sig hit
  have bounds := h.bounded name sig hit
  exact ⟨bounds _ (by simp [refs]), fun p mem => bounds _ (List.mem_append_left _
    (List.mem_map.mpr ⟨p, Array.mem_toList.mpr mem, rfl⟩))⟩

end ViveProofs.Inference.Headers
