-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Tuple
import Vive.C.Floating.Hosted.Program

/-!
# A public tuple call into a mixed worker

The parsed C wrapper performs its ordinary input and destination
checks. If it enters the worker, a trace through all nested calls
determines its private result slots and the final service state.
The standard C tuple adapter stages the pointer or aggregate result.
-/

namespace Vive.C.Floating.Hosted

open Scalar (TupleAdapter TupleResult Destinations Store)

def tupleInvoke (texts : List String) (a : TupleAdapter) (platform : Platform) (host : Services σ)
    (xs : List Int) (dst : Destinations) (caller : Store) (state : σ) (out : TupleResult) (final : σ) : Prop :=
  match Program.resolve texts a.target with
  | none => out = .undefined ∧ state = final
  | some w =>
    match a.start w xs dst caller with
    | .error ret => out = ret ∧ state = final
    | .ok initial =>
      ∃ k ok cells, Trace texts platform host k (.running w ⟨w.entry,initial⟩ []) state (.returned ok cells) final ∧
        out = a.finish dst caller (.returned ok cells)

def tupleCall (texts : List String) (text : String) (platform : Platform) (host : Services σ)
    (xs : List Int) (dst : Destinations) (caller : Store) (state : σ) (out : TupleResult) (final : σ) : Prop :=
  match Scalar.Parser.Tuple.parse text with
  | none => out = TupleResult.undefined ∧ state = final
  | some a => tupleInvoke texts a platform host xs dst caller state out final

end Vive.C.Floating.Hosted
