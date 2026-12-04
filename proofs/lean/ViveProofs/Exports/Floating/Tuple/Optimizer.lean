-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.RenderedFloating.Hosted.TupleProduct
import ViveProofs.Exports.Floating.Tuple.Preflight

/-!
# Correspondence of each tuple observation with its original worker

An optimizer witness transfers every formal slot in a return and
preserves the final service state. The word layout established by
the public adapter supplies the source input premises directly.
The same C platform and provider implementation execute on either
side of the comparison.
-/

namespace ViveProofs.Exports.Floating.Tuple

open Vive.Core Reference
open Vive.Compiler.RenderedFloating.Hosted (Origin TupleArtifact)
open Vive.Compiler.ValueABI (WordFrame)
open Renderer.Floating.Hosted (Environment SourceRun Compatible comparison)

variable {control : Bool}

def targetEnv (env : Environment p σ) : Origin p n q proc → Environment q σ
  | .direct => env
  | .optimized c => env.restrict c.providers

theorem same (env : Environment p σ) (o : Origin p n q proc) :
    (targetEnv env o).toServices = env.toServices := by cases o <;> rfl

theorem correspondence {env : Environment p σ} (origin : Origin p root q proc) (frame : WordFrame proc.decl n k false) :
    SourceRun p root policy env (arguments n k xs) m state ok values final ↔
      SourceRun q root policy (targetEnv env origin) (arguments n k xs) m state ok values final := by
  cases origin with
  | direct => rfl
  | optimized c => exact comparison c (supplied c.parameters frame xs)

variable {p : Checked} (c : TupleArtifact p name req) {env : Environment p σ}

theorem expected :
    Expected p name c.call.header control policy env m xs dst caller state out final ↔
      Expected c.target name c.call.header control policy (targetEnv env c.origin) m xs dst caller state out final := by
  unfold Expected Replies
  simp only [correspondence c.origin c.call.frame]

theorem artifact_iff (model : Compatible c.call.image platform) :
    Emitted req c.call.header.text c.call.header.inputs control platform env xs dst caller state out final ↔
      Expected p name c.call.header control policy env m xs dst caller state out final := by
  rw [expected c,← issued_iff c.call model]
  simp only [Emitted,same]

theorem source_complete (model : Compatible c.call.image platform)
    (run : SourceRun p name policy env (arguments c.call.header.inputs c.call.header.width xs) m state true vals final) :
    ABI.Tuple.Complete c.call.header.inputs c.call.header.width vals :=
  complete c.call model ((correspondence c.origin c.call.frame).mp run)

/-- Determine the public call from the actual runtime header and the
    current floating control registers. -/
theorem controlled_iff (model : Compatible c.call.image platform)
    (cert : Vive.C.Floating.Control.Certificate profile header envText) (r : Vive.C.Floating.Control.Registers) :
    Emitted req c.call.header.text c.call.header.inputs (cert.gate.test r) platform env xs dst caller state out final ↔
      (Available c.call.header profile.target r dst ∧ Replies p name c.call.header policy env m xs dst caller state out final) ∨
      (¬Available c.call.header profile.target r dst ∧ out = ABI.Tuple.declined c.call.header.byValue c.call.header.width caller ∧
        state = final) := by
  rw [artifact_iff (policy:=policy) (m:=m) c model,Expected,←eligibility _ cert r]
  split <;> rename_i h <;> simp [h]

/-- Refusal before worker entry requires no service or IEEE assumptions. -/
theorem rejected_iff (bad : ¬eligible c.call.header control dst) :
    Emitted req c.call.header.text c.call.header.inputs control platform env xs dst caller state out final ↔
      out = ABI.Tuple.declined c.call.header.byValue c.call.header.width caller ∧ state = final := by
  have enter := entered (control:=control) (platform:=platform) (env:=targetEnv env c.origin)
    (xs:=xs) (dst:=dst) (caller:=caller) (state:=state) (ret:=out) (final:=final) c.call
  rw [if_neg bad] at enter
  simpa only [Emitted,same] using enter

end ViveProofs.Exports.Floating.Tuple
