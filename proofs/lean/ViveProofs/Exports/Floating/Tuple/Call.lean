-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Tuple.Results
import Vive.C.Floating.Hosted.Tuple

/-!
# Resuming a public tuple call after a mixed worker

A completed worker on either side determines the same return status,
parameter values and service state. The public wrapper reads precisely
the promised positions on success. Its concrete result is determined
by the associated logical observation, regardless of which permitted
service history led to that observation.
-/

namespace ViveProofs.Exports.Floating.Tuple

open Vive.Core Reference
open Vive.Compiler.RenderedFloating.Hosted (TupleHeader IssuedTuple)
open Vive.Compiler.ValueABI (Words)
open Vive.C.Scalar (TupleResult TupleAdapter Store Destinations)
open Vive.C.Floating (Platform)
open Renderer.Floating.Hosted (Environment Trace SourceRun Compatible visible)
open ABI.Tuple (declined)

variable {p : Checked} {u : Vive.C.Export} {req : Result Vive.C.Export}
variable (c : IssuedTuple p root req) {env : Environment p σ}

def WorkerRun (c : IssuedTuple p root req) (host : Platform) (env : Environment p σ) (xs : Words) (dst : Destinations)
    (caller : Store) (st : σ) (out : TupleResult) (final : σ) :=
  ∃ len ok store, Trace c.product.unit host env len
    (Renderer.Floating.Hosted.begin c.image (arguments c.header.inputs c.header.width xs)) st (.returned ok store) final ∧
      out = c.header.adapter.finish dst caller (.returned ok store)

def Replies (p : Checked) (root : String) (a : TupleHeader u) (policy : RunPolicy) (env : Environment p σ)
    (m : Memory) (xs : Words) (dst : Destinations) (caller : Store) (st : σ) (out : TupleResult) (final : σ) :=
  ∃ ok vals, SourceRun p root policy env (arguments a.inputs a.width xs) m st ok vals final ∧
    out = publish a dst caller ok vals

theorem worker_iff (model : Compatible c.image host) :
    WorkerRun c host env xs dst caller state out final ↔ Replies p root c.header policy env m xs dst caller state out final := by
  have entry : Renderer.Floating.Hosted.Inputs c.image _ := supplied rfl c.frame xs
  constructor
  · rintro ⟨_,ok,store,trace,rfl⟩
    obtain ⟨slots,source,done⟩ := Renderer.Floating.Hosted.reverse trace (Renderer.Floating.Group.begin entry) model policy m
    exact ⟨ok,visible c.image.proc.decl slots,⟨_,slots,c.image.selected,source,rfl⟩,finished c done⟩
  · rintro ⟨ok,vals,⟨q,s,hit,run,rfl⟩,rfl⟩
    cases Option.some.inj (c.image.selected.symm.trans hit)
    obtain ⟨len,_,_,store,same,_,trace,done⟩ := Renderer.Floating.Hosted.forward run (Renderer.Floating.Group.begin entry) model
    cases same
    exact ⟨len,_,store,trace,(finished c done).symm⟩

theorem complete (model : Compatible c.image host)
    (run : SourceRun p root policy env (arguments c.header.inputs c.header.width xs) m st true vals final) :
    ABI.Tuple.Complete c.header.inputs c.header.width vals := by
  have entry : Renderer.Floating.Hosted.Inputs c.image _ := supplied rfl c.frame xs
  obtain ⟨q,s,hit,exec,rfl⟩ := run
  cases Option.some.inj (c.image.selected.symm.trans hit)
  obtain ⟨_,_,_,store,same,_,_,done⟩ := Renderer.Floating.Hosted.forward exec (Renderer.Floating.Group.begin entry) model
  cases same
  exact (collected c done).1

end ViveProofs.Exports.Floating.Tuple
