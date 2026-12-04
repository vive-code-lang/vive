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
    Expected p name c.call.header policy env m xs dst caller state out final ↔
      Expected c.target name c.call.header policy (targetEnv env c.origin) m xs dst caller state out final := by
  unfold Expected Replies
  simp only [correspondence c.origin c.call.frame]

theorem artifact_iff (model : Compatible c.call.image platform) :
    Emitted req c.call.header.text c.call.header.inputs platform env xs dst caller state out final ↔
      Expected p name c.call.header policy env m xs dst caller state out final := by
  rw [expected c,← issued_iff c.call model]
  simp only [Emitted,same]

theorem source_complete (model : Compatible c.call.image platform)
    (run : SourceRun p name policy env (arguments c.call.header.inputs c.call.header.width xs) m state true vals final) :
    ABI.Tuple.Complete c.call.header.inputs c.call.header.width vals :=
  complete c.call model ((correspondence c.origin c.call.frame).mp run)

end ViveProofs.Exports.Floating.Tuple
