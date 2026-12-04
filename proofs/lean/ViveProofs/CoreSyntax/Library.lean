-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Std.Manifest

namespace ViveProofs.CoreSyntax
open Vive.Std (Library)

/-- Builtin imports and primitive calls resolve the same manifest names. -/
theorem library_resolve_iff : Library.resolve n = .ok l ↔ n = l.name := by
  constructor
  · unfold Library.resolve
    intro h
    cases e : Library.all.find? (fun l => l.name == n) <;> simp [e] at h
    subst l
    have selected := List.find?_some e
    exact (eq_of_beq selected).symm
  · rintro rfl; cases l <;> rfl

end ViveProofs.CoreSyntax
