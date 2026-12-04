-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Naming.Span
import Vive.Surface.Export.Body

/-! The inliner reserves the first vacant serial across labels, slots, and return targets. -/
namespace ViveProofs.Cost.Naming

open Vive Vive.Surface.NameSupply

open Vive.Surface.Export.Inlining

def token (kind : String) := "_inl_" ++ kind

def inserted (s : State) (n : String) (i : Nat) := {s with occupied := s.occupied.insert n, serial := i+1}

theorem fresh_eq (s : State) (kind : String) :
    ∃ i, Search s.occupied.contains (token kind) s.serial i ∧
      let n := candidate (token kind) i
      fresh kind s = .ok n (inserted s n i) ∧ i ≤ s.serial + s.occupied.size := by
  obtain ⟨i,h,bound⟩ := finite (covered (stem:=token kind) (start:=s.serial) s.occupied)
  refine ⟨i,h,?_,by simpa using bound⟩
  change (let (j,name) := first s.occupied.contains (token kind) s.serial
          EStateM.Result.ok name (inserted s name j)) = _
  rw [h.result]

def SpanOf (s t : State) (calls : Nat) := Span s.occupied s.serial t.occupied t.serial calls

theorem fresh_used (tag : Tagged (token kind)) (ok : fresh kind s = .ok name t) :
    SpanOf s t 1 ∧ name ∉ s.occupied ∧ name ∈ t.occupied := by
  obtain ⟨j,h,eq,_⟩ := fresh_eq s kind
  obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj (eq.symm.trans ok)
  exact ⟨h.span tag,by simp [Std.HashSet.mem_iff_contains,h.fresh],by simp [inserted]⟩

theorem fresh_name (ok : fresh kind s = .ok name t) :
    t.serial > s.serial ∧ t.serial - s.serial ≤ s.occupied.size + 1 ∧ t.occupied = s.occupied.insert name ∧
      name ∉ s.occupied ∧ ∀ j, s.serial ≤ j → j+1 < t.serial → candidate (token kind) j ∈ s.occupied := by
  obtain ⟨i,h,eq,bound⟩ := fresh_eq s kind
  obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj (eq.symm.trans ok)
  have lower := h.mono
  simp only [inserted,true_and]
  refine ⟨by omega,by omega,by simp [Std.HashSet.mem_iff_contains,h.fresh],fun j le_ lt=>?_⟩
  exact Std.HashSet.mem_iff_contains.mpr (h.minimal le_ (by omega))

end ViveProofs.Cost.Naming
