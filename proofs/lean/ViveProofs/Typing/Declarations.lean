-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Frontend.VariantShapes
import Vive.Core.Check.Signatures
import Vive.Core.KeyLower.Provenance

/-! The file, module and text frontends establish the declarative
    nominal typing rules by construction and ordinary checking. Name
    lookup and all field rules survive specialization at a chosen root. -/

namespace ViveProofs.Typing

open Vive.Core Vive.Core.Typing

structure Nominals (records : List Record) : Prop where
  distinct : (records.map Record.name).Nodup
  fields : ∀ r ∈ records, Nominal records r

theorem Nominals.perm (valid : Nominals rs) (same : ts.Perm rs) : Nominals ts := by
  have lookup : Check.SameLookup rs ts := findDecl?_perm same.symm valid.distinct
  refine ⟨(same.map Record.name).nodup_iff.mpr valid.distinct,fun r h => ?_⟩
  rw [← lookup.nominal]
  exact valid.fields r (same.subset h)

theorem Nominals.lowered (valid : Nominals p.records) (done : lowerKeys p root keep = .ok q) :
    Nominals q.records := valid.perm (lowerKeys_records done)

/-- The input text establishes the variant metadata assumed by the
    Core declaration checker. Ordinary admission then supplies all
    of the field, anchor, parameter and layout rules. -/
theorem modules_nominal (done : Vive.Compiler.check modules = .ok p) : Nominals p.records := by
  obtain ⟨_,source,checked⟩ := Result.bind_ok done
  exact ⟨check_records_distinct checked, (check_nominals_iff checked).mpr (Vive.Frontend.declarations_shape source)⟩

theorem files_nominal (done : Vive.Compiler.fromFiles files = .ok p) : Nominals p.records := by
  obtain ⟨_,_,checked⟩ := Result.bind_ok done
  exact modules_nominal checked

theorem source_nominal (done : Vive.Compiler.fromSource text = .ok p) : Nominals p.records := by
  obtain ⟨_,_,checked⟩ := Result.bind_ok done
  exact modules_nominal checked

/-- The exact graph used by the sequential reference runner retains
    the nominal types established by file loading. -/
theorem selected_nominal (done : Vive.Compiler.fromFiles files = .ok p) (lower : lowerKeys p root = .ok q) :
    Nominals q.declineAssembly.records := by
  have retained := (files_nominal done).lowered lower
  exact retained

end ViveProofs.Typing

