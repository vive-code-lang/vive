-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Domain
import ViveProofs.Renderer.Views.Region.Artifact
import ViveProofs.Arithmetic.Ambient.Region.Execution

/-!
# Active C reduction and Core provider execution

The numerical environment is shared by the source's declared
provider and the expression in the activated helper. When the
actual shape accepts, the caller-visible results and host states
of that source procedure coincide with the helper's outcomes.
The source returns success, preserves its memory, and updates
exactly the configured output in its argument prefix. The same
statement applies to an actual authorized export using the
preprocessor settings read from its runtime header.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open C.Views.Region
open Native.ViewC.Region (recipe Accelerated Selection)
open C.Views.Runtime (Active)
open Compiler.Rendered.Views.Arithmetic (emit configuredEmit)
open Compiler.Rendered.Authority (Preview)
open ViveProofs.Arithmetic.Ambient.Region (Service Sees result)

variable {src : Checked} {q : CheckedProc} {k : Kernel} {args : Args} {m : Memory}
variable {host : IEEE.Ambient.Formula.Host σ} {oracle : Provider.Oracle σ}

def Observes (k : Kernel) (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (q : CheckedProc) (x : Reference.Ambient.Region.Input) :=
  Sees p policy oracle q 0 (entrySlots q ((recipe k.data).arguments x)) x.mem

def Produces (k : Kernel) (platform : C.ByteIO.Host) (args : Args) (views : Nat → ByteView) (m : Memory)
    (host : IEEE.Ambient.Formula.Host σ) (st : σ) (out : Machine.Stop) (mem : Memory) (last : σ) :=
  ∃ v, k.data.Runs platform args host st v last ∧
    out = ViveProofs.Arithmetic.Ambient.Region.result (recipe k.data) (logical args views m) v ∧ mem = m

theorem equivalent (a : Accelerated src q k) (agree : k.Agrees) (same : Service a.code.toCycle oracle host)
    (inputs : Inputs k.data args views m) (accept : k.shape.admits args) :
    Observes k src policy oracle q (logical args views m) st out mem last ↔
      Produces k ⟨some big,true⟩ args views m host st out mem last := by
  unfold Observes Produces
  rw [ViveProofs.Arithmetic.Ambient.Region.execution a.code same (ready a.ready agree inputs accept)]
  simp only [meaning,executes agree inputs accept]
  rfl

theorem selected (s : Surface.Selected input text registry root) (preview : Preview req input s.graph root)
    (grants : preview.names ⊆ given) (rt : Active env big header)
    (active : C.Preprocessor.Arithmetic.enabled rt.source.macros)
    (speed : C.Preprocessor.Speed.enabled rt.source.macros = fast)
    (made : emit true (some fast) (.ok preview.product) = .ok chosen)
    (e : Selection s.graph key symbol chosen.unit)
    (same : Service e.reduction.code.toCycle oracle host)
    (supplied : Inputs e.entry.kernel.data args views m) (accepted : e.entry.kernel.shape.admits args) :
    configuredEmit env.settings rt.source.macros ((req.withGrants given).emit input root) = .ok chosen ∧
    (Observes e.entry.kernel s.graph policy oracle e.proc (logical args views m) st out mem last ↔
      Produces e.entry.kernel rt.host args views m host st out mem last) := by
  constructor
  · rw [Exports.Authority.includes preview s.reachableNamed grants,Compiler.Rendered.Views.Arithmetic.issued,active,speed]
    exact made
  · rw [both_orders rt active]
    exact equivalent e.reduction e.entry.agrees same supplied accepted

end ViveProofs.Renderer.Views.Region
