-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Hosted.Catalog
import Vive.Core.Reference.Ambient.Service

/-!
# Provider environments for a selected mixed graph

The numerical and external calls can act on a shared state. The
word provider is required to initialize each output promised by
the declaration for the exit it returns. A numerical environment
alone embeds by supplying the empty external response relation.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference Native
open Vive.C.Floating.Hosted (Services)
open Vive.IEEE.Ambient.Formula (Host)
open ScalarC.Hosted (Supplies catalog oracle Catalog)
open Native.FloatingC.Hosted (Includes Subset)

structure Environment (p : Checked) (σ : Type) extends Services σ where
  registry : Catalog
  includes : Includes registry p
  supplied : Supplies registry words

def Environment.of (svc : Services σ) (valid : Supplies (catalog p) svc.words) : Environment p σ :=
  ⟨svc,catalog p,fun _ _ h => h,valid⟩

def Environment.restrict (env : Environment p σ) (valid : Subset p q) : Environment q σ :=
  ⟨env.toServices,env.registry,fun _ _ found => env.includes _ _ (valid.includes _ _ found),env.supplied⟩

def Environment.fromNumeric (host : Host σ) : Environment p σ :=
  .of ⟨host,fun _ _ _ _ _ => False⟩ (by intro _ _ _ _ _ _ _ bad; exact bad.elim)

instance : Coe (Host σ) (Environment p σ) := ⟨Environment.fromNumeric⟩

def Environment.serve (env : Environment p σ) : Provider.Oracle σ := fun leaf =>
  match leaf with
  | .external _ => oracle env.registry env.words leaf
  | _ => Reference.Ambient.serve env.numeric leaf

theorem serves_numeric (host : Host σ) : (Environment.fromNumeric (p := p) host).serve = Reference.Ambient.serve host := by
  funext leaf
  cases leaf <;> try rfl
  funext args mem st reply final
  simp [Environment.serve,Environment.fromNumeric,Environment.of,ScalarC.Hosted.oracle,Reference.Ambient.serve]

theorem Environment.same (env : Environment p σ) (valid : Subset p q) : (env.restrict valid).serve = env.serve := rfl

end ViveProofs.Renderer.Floating.Hosted
