-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Steps

namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface.Package
open Vive.Surface.Package.Manifest (Files)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Observation M}

def headerPaths (root : System.FilePath) (h : Option Header) := h.toList.flatMap fun x => locations root x.disk x.path

theorem Start.locations (begin_ : Start o r spec h first draft) :
    draft.files.paths.toList = first.paths.toList ++ headerPaths r.root h := by
  rw [begin_.files]
  cases h <;> simp [headerPaths,Files.path,Manifest.locations]

theorem Start.units (begin_ : Start o r spec h first draft) : draft.files.units = first.units := by
  rw [begin_.files]; cases h <;> rfl

def keys (f : Files) := f.units.toList.map InputFile.disk

structure Unique (ordinary : List String) (f : Files) : Prop where
  disks : ∀ k, k ∈ f.disks ↔ k ∈ ordinary ∨ k ∈ keys f
  distinct : (keys f).Nodup
  separate : ∀ k ∈ keys f, k ∉ ordinary

theorem Unique.start (ordinary : List String) : Unique ordinary {disks := Std.HashSet.ofList ordinary} := by
  constructor <;> simp [keys,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]

theorem Unique.located (h : Unique ordinary f) : Unique ordinary (f.path root name path) := ⟨h.disks,h.distinct,h.separate⟩

theorem Start.unique (h : Start o r spec hdr first draft) (prior : Unique ordinary first) : Unique ordinary draft.files := by
  rw [h.files]
  cases hdr
  · exact prior
  · exact prior.located

theorem Unique.pushed (start : Unique ordinary f) (new_ : inc.unit.disk ∉ f.disks) : Unique ordinary (f.receive inc) := by
  let file := inc.unit.disk
  have fresh := mt (start.disks file).mpr new_
  obtain ⟨free,missing⟩ := not_or.mp fresh
  have more : keys (f.receive inc) = keys f ++ [file] := by simp [keys,file,Files.receive]
  constructor
  · intro k
    change k ∈ f.disks.insert file ↔ _
    rw [Std.HashSet.mem_insert,start.disks,more,List.mem_append]
    simp only [beq_iff_eq,List.mem_singleton]
    constructor
    · rintro (eq|old|prev)
      · exact .inr (.inr eq.symm)
      · exact .inl old
      · exact .inr (.inl prev)
    · rintro (old|prev|eq)
      · exact .inr (.inl old)
      · exact .inr (.inr prev)
      · exact .inl eq.symm
  · rw [more,List.Nodup,List.pairwise_append]
    refine ⟨start.distinct,by simp,?_⟩
    intro k hit v one
    cases List.mem_singleton.mp one
    exact fun eq => missing (eq ▸ hit)
  · rw [more]
    intro k h
    rcases List.mem_append.mp h with old | hit
    · exact start.separate _ old
    cases List.mem_singleton.mp hit
    exact free

theorem Step.unique (h : Step o r mode file a e b) (ok : Unique ordinary a.files) : Unique ordinary b.files := by
  rw [h.result]
  apply Unique.pushed ok.located
  change e.file.disk ∉ a.files.disks
  rw [h.checked.disk]
  exact h.fresh

theorem Steps.unique (h : Steps o r a listed es b) (ok : Unique ordinary a.files) : Unique ordinary b.files := by
  induction h with
  | nil => exact ok
  | cons one _ ih => exact ih (one.unique ok)

end ViveProofs.Effects.Package.Manifest
