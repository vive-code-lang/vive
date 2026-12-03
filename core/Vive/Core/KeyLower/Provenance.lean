-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower
import Vive.Core.Check.Provenance

/-! Generic specialization replaces procedures. Every nominal layout in the
    resulting graph is an original record, including host borrowing metadata. -/
namespace Vive.Core

open Result

namespace KeyLower

theorem ConcreteImage.build_records (done : ConcreteImage.build p entry all wanted = .ok image) :
    image.program.records = p.records := by
  unfold ConcreteImage.build at done
  obtain ⟨_, _, done⟩ := bind_ok done
  obtain ⟨_, _, done⟩ := bind_ok done
  cases done
  rfl

theorem ConcreteImage.prune_records (image : ConcreteImage)
    (done : image.prune source checked entry roots = .ok graph) : graph.records = checked.records := by
  obtain ⟨_, _, done⟩ := bind_ok done
  obtain ⟨_, _, done⟩ := bind_ok done
  cases flag : (source.procs.filter fun proc => !proc.decl.valueInputs.isEmpty).isEmpty <;>
    simp only [flag, Bool.false_eq_true, ↓reduceIte, pure_bind] at done <;> cases done <;> rfl

theorem lowerInstances_records (done : lowerInstances p entry all keep roots = .ok result) :
    result.1.records.Perm p.records := by
  unfold lowerInstances at done
  obtain ⟨requests, _, done⟩ := bind_ok done
  by_cases reuse : (keep && p.methods.isEmpty && requests.isEmpty && all.all (·.types.isEmpty)) = true
  all_goals simp only [reuse, ↓reduceIte, pure_bind] at done
  · cases done
    exact .refl _
  · obtain ⟨image, built, done⟩ := bind_ok done
    obtain ⟨checked, accepted, done⟩ := bind_ok done
    have perm := ConcreteImage.recheck_records accepted
    rw [ConcreteImage.build_records built] at perm
    have retain (g f : Checked) (ok : image.prune p g entry roots = .ok f)
        (eq : g.records = checked.records) : f.records.Perm p.records := by
      rw [ConcreteImage.prune_records image ok, eq]
      exact perm
    cases edits : p.residentEdits.isEmpty <;> simp only [edits, Bool.false_eq_true, ↓reduceIte] at done
    all_goals
      repeat' first
        | solve
          | obtain ⟨f, h, done⟩ := bind_ok done
            have valid := retain _ f h rfl
            cases done
            exact valid
        | obtain ⟨_, _, done⟩ := bind_ok done
        | solve | cases done; exact perm
        | split at done
        | dsimp only at done

end KeyLower

/-- The reference runner specializes a single root. Its declaration
order can change, preserving the full layout and nominal name of each record. -/
theorem lowerKeys_records (done : lowerKeys p name keep = .ok graph) : graph.records.Perm p.records := by
  unfold lowerKeys at done
  obtain ⟨_, _, done⟩ := bind_ok done
  obtain ⟨_, made, eq⟩ := bind_ok done
  cases eq
  exact KeyLower.lowerInstances_records made

end Vive.Core
