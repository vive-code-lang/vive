-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Publication.Headers
import ViveProofs.Packages.Codec.Issued.Loader

/-! Checked signatures of dependency images are reusable in the next
    package. Coalescing preserves the first declaration of each name,
    including when the selected implementation comes from a later image. -/
namespace ViveProofs.Packages.Publication.Naming
open Vive.Core
open Result
open Codec (Image image)
open Vive.Compiler.Package (admit coalesce imported admitSources)
open Diagnostics.Editor (Returned)
open Cost.Cache (Request)

def Headers (u : Image) := ∀ m ∈ u.members, Valid m.signature ∧ m.signature.body = #[]

def Dependencies (us : List Image) := ∀ u ∈ us, Headers u

theorem produced (run : admit identity modules deps prev origins hidden refine_ edits symbols = .ok product) :
    Headers product.image := by
  obtain ⟨_,_,_,_,_,rows⟩ := published run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,issued⟩ := Publication.admitted run
  intro m mem
  refine ⟨(rows m mem).2,?_⟩
  obtain ⟨row,_,from_⟩ := issued.fromSource _ mem
  rw [from_.signature,mark]
  split <;> rfl

theorem loaded (run : Returned (admitSources req deps old overlay) s a t) : Headers a.product.image :=
  produced (Loader.admitted_product run)

theorem Headers.wire (ok : Headers u) : Headers (image u) := by
  intro m mem
  obtain ⟨v,inside,rfl⟩ := List.mem_map.mp mem
  have same : (Codec.member v).signature = v.signature := by
    have eq : v.signature.body.map Codec.text = v.signature.body := by simp [(ok v inside).2]
    exact congrArg (fun lines => {v.signature with body := lines}) eq
  rw [same]
  exact ok v inside

theorem Dependencies.coalesced (deps : Dependencies us) (merged : coalesce us = .ok u) : Headers u := by
  intro m mem
  obtain ⟨v,source,n,member,eq⟩ := Loaded.source_signature merged mem
  rw [eq]
  exact deps v source n member

theorem Headers.imported (h : Headers u) (inputs : imported [u] = .ok env) :
    ∀ m ∈ env.members, Valid m.signature := by
  intro d mem
  have names := List.mem_map_of_mem (f := Admission.Member.signature) mem
  rw [Loaded.imported_signatures inputs] at names
  obtain ⟨m,member,eq⟩ := List.mem_map.mp names
  rw [←eq]
  exact (h m member).1

theorem batch (deps : Dependencies r.dependencies) (made : Request.prepare r = .ok job) :
    ∀ d ∈ job.batch.program.procs, Valid d := by
  obtain ⟨u,merge,more⟩ := bind_ok made
  obtain ⟨⟨src,hs⟩,read,more⟩ := bind_ok more
  obtain ⟨env,load_,more⟩ := bind_ok more
  obtain ⟨b,bind_,more⟩ := bind_ok more
  cases more
  have remote := (deps.coalesced merge).imported load_
  change ∀ d ∈ b.source.procs, Valid d
  rw [(Admission.bound_records bind_).2.1]
  intro d mem
  rcases List.mem_append.mp mem with own | external_
  · exact (prepared read bind_ own).2
  · obtain ⟨m,hit,rfl⟩ := List.mem_map.mp external_
    exact remote m hit

end ViveProofs.Packages.Publication.Naming
