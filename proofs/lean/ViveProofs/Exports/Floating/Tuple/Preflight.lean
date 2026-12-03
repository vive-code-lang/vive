-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Tuple.Call

/-!
# The range checks and public tuple outcome

Result pointers for a multi-output call denote non-null, in-bounds,
nonoverlapping eight-byte ranges. The checked test at the public
entry implements the required range predicate. A failed check
returns with the initial store and environment before any request.
On admission the worker executes with its shared service state.
-/

namespace ViveProofs.Exports.Floating.Tuple

open Vive.Core Reference
open Vive.Compiler.RenderedFloating.Hosted (TupleHeader IssuedTuple)
open Vive.Compiler.ValueABI (Words)
open Vive.C.Scalar (TupleResult TupleAdapter Store Destinations)
open Vive.C.Floating (Platform)
open Renderer.Floating.Hosted (Environment Compatible)
open ABI.Tuple (DestinationsOK declined)

def preflight (h : TupleHeader prod) (dst : Destinations) := h.adapter.ranges.all (·.passes dst)

theorem ranges (h : TupleHeader prod) (dst) : preflight h dst ↔ DestinationsOK h.adapter dst :=
  ABI.Tuple.range_decision h.adapter h.view.shape.ranges

def Expected (p : Checked) (n : String) (a : TupleHeader prod) (policy : RunPolicy) (env : Environment p σ)
    (m : Memory) (xs : Words) (dst : Destinations) (caller : Store) (st : σ) (ret : TupleResult) (final : σ) :=
  if preflight a dst then Replies p n a policy env m xs dst caller st ret final
    else ret = declined a.byValue a.width caller ∧ st = final

def Emitted (req : Result Vive.C.Export) (text : String) (n : Nat) (platform : Platform) (env : Environment p σ)
    (xs : Words) (dst : Destinations) (caller : Store) (st : σ) (out : TupleResult) (final : σ) :=
  ∃ prod, req = .ok prod ∧ text ∈ prod.unit.definitions ∧
    Vive.C.Floating.Hosted.tupleCall prod.unit.definitions text platform env.toServices (ABI.Tuple.args xs n) dst caller st out final

variable {p : Checked} {req : Result Vive.C.Export} (c : IssuedTuple p root req) {env : Environment p σ}

theorem entered :
    Emitted req c.header.text c.header.inputs platform env xs dst caller state ret final ↔
      if preflight c.header dst then WorkerRun c platform env xs dst caller state ret final
      else ret = declined c.header.byValue c.header.width caller ∧ state = final := by
  have checks : c.header.adapter.checks = [] := c.header.view.shape.checks
  simp only [Emitted,c.emitted,Except.ok.injEq,exists_eq_left',c.header.member,true_and,
    Vive.C.Floating.Hosted.tupleCall,c.header.view.parsed,Vive.C.Floating.Hosted.tupleInvoke,c.image.resolved,
    TupleAdapter.start,if_pos c.called,checks,Vive.C.Scalar.admitted]
  by_cases ok : preflight c.header dst
  · rw [if_pos ok]
    change c.header.adapter.ranges.all (·.passes dst) = true at ok
    rw [if_pos ok,same_storage _ _ _ c.header.width]
    rfl
  · rw [if_neg ok]
    change ¬c.header.adapter.ranges.all (·.passes dst) = true at ok
    rw [if_neg ok,ABI.Tuple.Shape.refused c.header.view.shape]
    rfl

theorem issued_iff (model : Compatible c.image platform) :
    Emitted req c.header.text c.header.inputs platform env xs dst caller state out final ↔
      Expected p root c.header policy env m xs dst caller state out final := by
  rw [entered c,Expected]
  split
  · exact worker_iff c model
  · rfl

end ViveProofs.Exports.Floating.Tuple
