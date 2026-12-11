-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Addresses

/-! Exact document selection for separator-bearing diagnostics and overlapping path prefixes. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

open Vive.Editor
open Vive.Surface.Frame LocatedMessage

def Maximal (paths : List String) (message path : String) :=
  ∀ f ∈ paths, (LocatedMessage.forFile message f).isSome → f.length ≤ path.length

/-- Successful recognition with the longest matching path. Its
    length uniquely determines the name among recognized paths. -/
structure Choice (paths : List String) (message : String) (p : LocatedMessage.Diagnostic) : Prop where
  member : p.file ∈ paths
  decoded : LocatedMessage.forFile message p.file = some p
  longest : Maximal paths message p.file

theorem Choice.unique (h : Choice paths msg p) (other : Choice paths msg q) : p = q := by
  have first := h.longest _ other.member (Option.isSome_iff_exists.mpr ⟨_,other.decoded⟩)
  have second := other.longest _ h.member (Option.isSome_iff_exists.mpr ⟨_,h.decoded⟩)
  have file := same_length h.decoded other.decoded (Nat.le_antisymm second first)
  have hit := h.decoded
  rw [file,other.decoded] at hit
  exact (Option.some.inj hit).symm

private def Valid (paths : List String) (msg : String) : Option LocatedMessage.Diagnostic → Prop
  | none => ∀ f ∈ paths, LocatedMessage.forFile msg f = none
  | some p => Choice paths msg p

private theorem keep (h : Choice paths msg p) (bound : (LocatedMessage.forFile msg f).isSome → f.length ≤ p.file.length) :
    Choice (paths ++ [f]) msg p := by
  refine ⟨List.mem_append_left _ h.member,h.decoded,?_⟩
  intro key mem ok
  rcases List.mem_append.mp mem with earlier | hit
  · exact h.longest _ earlier ok
  cases List.mem_singleton.mp hit
  exact bound ok

private theorem choose (ok : LocatedMessage.forFile msg f = some p) (le : Maximal paths msg f) :
    Choice (paths ++ [f]) msg p := by
  have name := (recognized ok).1
  refine ⟨by simp [name],by rwa [name],?_⟩
  rw [name]
  intro path mem hit
  rcases List.mem_append.mp mem with earlier | at_
  · exact le path earlier hit
  simp [List.mem_singleton.mp at_]

private theorem step (ok : Valid paths msg best) : Valid (paths ++ [f]) msg (LocatedMessage.prefer msg best f) := by
  unfold LocatedMessage.prefer
  cases best with
  | none =>
    cases query : LocatedMessage.forFile msg f with
    | none =>
      intro k h
      rcases List.mem_append.mp h with old | fresh
      · exact ok k old
      rwa [List.mem_singleton.mp fresh]
    | some p =>
      exact choose query (by
        intro k h seen
        rw [ok k h] at seen
        contradiction)
  | some old =>
    change Choice paths msg old at ok
    split
    · rename_i ge
      exact keep ok (fun _ => by simpa using ge)
    · rename_i lt
      cases query : LocatedMessage.forFile msg f with
      | none => exact keep ok (by simp [query])
      | some p =>
        have le : old.file.length ≤ f.length := by simp at lt; omega
        exact choose query (fun k h found => Nat.le_trans (ok.longest k h found) le)

private theorem advance (more : List String) (h : Valid seen msg best) :
    Valid (seen ++ more) msg (more.foldl (LocatedMessage.prefer msg) best) := by
  induction more generalizing seen best with
  | nil => simpa
  | cons f next ih => simpa [List.append_assoc] using ih (step (f := f) h)

private theorem valid (paths : List String) (msg : String) :
    Valid paths msg (paths.foldl (LocatedMessage.prefer msg) none) :=
  advance paths (seen := []) (by simp [Valid])

theorem selected_iff (paths : List String) (msg : String) :
    LocatedMessage.inFiles paths msg = some p ↔ Choice paths msg p := by
  unfold LocatedMessage.inFiles
  have pick := valid paths msg
  cases result : paths.foldl (LocatedMessage.prefer msg) none <;> rw [result] at pick
  · constructor
    · intro bad; contradiction
    · intro h
      have impossible := pick _ h.member
      rw [h.decoded] at impossible
      contradiction
  · exact ⟨fun he => Option.some.inj he ▸ pick,fun h => congrArg some (Choice.unique pick h)⟩

theorem recognized_render (member : file ∈ paths) (longest : Maximal paths (render (some file) n a why) file) :
    Problem.inFiles paths (render (some file) n a why) = Problem.atAddress file n a why := by
  have h : Choice paths (render (some file) n a why) ⟨file,n,a,why⟩ :=
    ⟨member,forFile ..,longest⟩
  simp [Problem.inFiles,(selected_iff ..).mpr h]

theorem fallback (missing : ∀ f ∈ paths, LocatedMessage.forFile msg f = none) : Problem.inFiles paths msg = Problem.read msg := by
  unfold Problem.inFiles
  split
  · rename_i p eq
    have c := (selected_iff ..).mp eq
    have no := c.decoded
    rw [missing _ c.member] at no
    contradiction
  · rfl

end ViveProofs.Diagnostics.Editor
