-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Instances
import ViveProofs.Inference.Persistence.Published
import ViveProofs.Inference.Persistence.Admission

/-! The private-signature inference model can now read every
    template position from its authored header. Its premises are
    stated on the resolved units and their type environment. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open Vive.Core.Result (bind_ok)
open Persistence (Output)

def schema (units : Array Input) (env : TypeEnv) :=
  Headers.specification (workList units) env (schemes env units)

def Recognized (units : Array Input) (env : TypeEnv) :=
  Headers.Recognized (schema units env) (Headers.declarations (workList units))

theorem prepared_schemes (ok : checkPrepared units env ext pub = .ok out) :
    Elaboration.Templates.collect units env pub = .ok (schemes env units) ∧ LegalGroup units env pub := by
  unfold checkPrepared at ok
  obtain ⟨ts, read, _⟩ := bind_ok ok
  obtain ⟨legal, rfl⟩ := collect_headers read
  exact ⟨read, legal⟩

theorem checkPrepared_output (ok : checkPrepared units env ext pub = .ok out) (model : Recognized units env) :
    Output (workList units) env (schemes env units) out.functions :=
  Persistence.checkPrepared_output ok (prepared_schemes ok).1 model

/-- Source signatures at ordinary names retain every declared or
    uniquely forced eligible type. The caller equations obtain
    template results and argument positions from authored names. -/
theorem checkProgram_output (ok : checkProgram units imports = .ok out) :
    ∃ env, environment units imports = .ok env ∧ LegalGroup units env {} ∧
      (Recognized units env → Output (workList units) env (schemes env units) out.functions) := by
  obtain ⟨env, init, checked⟩ := bind_ok ok
  exact ⟨env, init, (prepared_schemes checked).2, checkPrepared_output checked⟩

/-- All templates in a successfully checked group are ready for
    syntactic specialization at every declared numeric argument.
    The selected body is then subject to ordinary type checking. -/
theorem checkPrepared_specialize {key : String} (ok : checkPrepared units env ext pub = .ok out)
    (hit : (schemes env units)[key]? = some t) (arg : (env.domain a).isSome) (name : String) :
    ∃ d, Elaboration.Templates.instantiate t a name = .ok d ∧ Specialized env t a name d :=
  specialize (prepared_schemes ok).1 hit arg name

end ViveProofs.Inference.Templates
