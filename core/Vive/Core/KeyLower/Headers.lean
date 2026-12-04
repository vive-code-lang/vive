-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Workers

/-! A reconstructed worker has already had its parameters substituted.
    The deferred map form is elaborated from its stored specification
    when the checker binds declarations. -/
namespace Vive.Core.KeyLower
open Result

def Header (d : Proc) := d.params = [] ∨ (d.byteMap.isSome ∧ d.nativeLeaf = none)

def Headers (p : Program) := ∀ d ∈ p.procs, Header d

theorem clone_header (done : clone p named fallback inst symbol key clock = .ok proc) : Header proc := by
  unfold clone at done
  obtain ⟨worker, _, done⟩ := bind_ok done
  dsimp only at done
  split at done
  · obtain ⟨_, _, done⟩ := bind_ok done
    cases done
    exact .inl rfl
  rename_i ordinary
  simp only [pure_bind] at done
  split at done
  · cases done
    exact .inr ⟨rfl, by simpa using ordinary⟩
  obtain ⟨_, _, done⟩ := bind_ok done
  obtain ⟨_, _, done⟩ := bind_ok done
  cases done
  exact .inl rfl

/-- A declaration in the image is either an ordinary clone or one
    of the procedures emitted by the structural key library. -/
theorem ConcreteImage.headers {requests : List (Keys.Kind × Ty)} (built : ConcreteImage.build p name all requests imageLayout = .ok image) :
    ∃ helpers, Keys.generate p.records requests (keySymbol name requests) (helperSymbol name) = .ok helpers ∧
      ∀ d ∈ image.program.procs, Header d ∨ d ∈ helpers := by
  obtain ⟨workers, each, rest⟩ := bind_ok built
  obtain ⟨helpers, produced, rest⟩ := bind_ok rest
  cases rest
  refine ⟨_, produced, fun d member => ?_⟩
  rcases List.mem_append.mp member with worker | helper
  · obtain ⟨original, selected, rfl⟩ := List.mem_map.mp worker
    obtain ⟨pair, _, cloned⟩ := mapM_produced each selected
    obtain ⟨_, _⟩ := pair
    have ready := clone_header cloned
    split <;> exact .inl ready
  · exact .inr helper

theorem ConcreteImage.plain_headers (built : ConcreteImage.build p name all [] imageLayout = .ok image) : Headers image.program := by
  obtain ⟨helpers, made, each⟩ := ConcreteImage.headers built
  change Except.ok [] = .ok helpers at made
  cases made
  exact fun d member => (each d member).resolve_right (by simp)

end Vive.Core.KeyLower
