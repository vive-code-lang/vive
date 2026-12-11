-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallAccess

namespace Vive.Core

theorem Ty.octet_source (ok : Ty.lendsOctets source target) :
    source = .buf .octet ∨ source = .ref (.buf .octet) ∨ source = .slice .octet := by
  cases source <;> try exact (Bool.false_ne_true ok).elim
  case' buf elem | slice elem => cases elem <;> try exact (Bool.false_ne_true ok).elim
  case' ref t =>
    cases t <;> try exact (Bool.false_ne_true ok).elim
    rename_i elem
    cases elem <;> try exact (Bool.false_ne_true ok).elim
  all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

/-- A dense octet loan is shareable or borrows an owned buffer for editing. -/
theorem Ty.octet_view (ok : Ty.lendsOctets source target) :
    (target = .bytes ∧ source.sharesOctets target) ∨ (target = .mutbytes ∧ source = .buf .octet) := by
  rcases Ty.octet_source ok with rfl | rfl | rfl
  all_goals
    cases target <;> first
      | exact (Bool.false_ne_true ok).elim
      | exact .inl ⟨rfl,rfl⟩
      | exact .inr ⟨rfl,rfl⟩

end Vive.Core
