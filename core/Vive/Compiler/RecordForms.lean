-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import Vive.Frontend.RecordForms
import Vive.Core.KeyLower.Provenance

/-! Specialization retains the nominal layouts issued by source modules. -/
namespace Vive.Core

theorem RecordForms.lowered (forms : RecordForms p.records) (lower : lowerKeys p name = .ok g) :
    RecordForms g.declineAssembly.records := by
  have same := forms.perm (lowerKeys_records lower)
  unfold Checked.declineAssembly
  exact same

end Vive.Core

namespace Vive.Compiler
open Vive.Core

/-- Ordinary admission returns the original nominal declarations ordered by
    dependency level, so it retains the source's classification of host views. -/
theorem module_forms (done : Vive.Compiler.check modules = .ok p) : RecordForms p.records := by
  unfold Vive.Compiler.check at done
  obtain ⟨_, parsed, checked⟩ := Vive.Core.Result.bind_ok done
  exact (Vive.Frontend.declaration_forms parsed).perm (check_records checked)

theorem file_forms (done : Vive.Compiler.fromFiles files = .ok p) : RecordForms p.records := by
  obtain ⟨_, _, checked⟩ := Vive.Core.Result.bind_ok done
  exact module_forms checked

theorem source_forms (done : Vive.Compiler.fromSource text = .ok p) : RecordForms p.records := by
  obtain ⟨_, _, checked⟩ := Vive.Core.Result.bind_ok done
  exact module_forms checked

end Vive.Compiler
