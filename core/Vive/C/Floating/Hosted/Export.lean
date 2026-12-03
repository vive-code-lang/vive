-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Hosted.Program

/-!
# Public C call with synchronous numerical and external effects

The adapter tests the caller's control state, reaches the private
worker by its emitted symbol and stages one scalar result. A completed
worker trace returns with the host's state after its last service call.
The wrapper publishes the private result only after success.
-/

namespace Vive.C.Floating.Hosted

open Scalar (Store Status)

def invoke (texts : List String) (a : Adapter) (ctrl : Bool) (platform : Platform) (svc : Services σ)
    (xs : List Int) (dst : Nat) (caller : Store) (state : σ) (out : Status) (final : σ) : Prop :=
  if a.permits ctrl then
    match Program.resolve texts a.call.target with
    | none => out = Status.undefined ∧ state = final
    | some w =>
      match a.call.start w xs caller with
      | .error ret => out = ret ∧ state = final
      | .ok initial =>
        ∃ k ok cells, Trace texts platform svc k (.running w ⟨w.entry,initial⟩ []) state (.returned ok cells) final ∧
          out = a.call.finish dst caller (.returned ok cells)
  else out = .returned false caller ∧ state = final

def publicCall (texts : List String) (text : String) (ctrl : Bool) (platform : Platform) (svc : Services σ)
    (xs : List Int) (dst : Nat) (caller : Store) (state : σ) (out : Status) (final : σ) : Prop :=
  match Parser.parseAdapter text with
  | none => out = Status.undefined ∧ state = final
  | some a => invoke texts a ctrl platform svc xs dst caller state out final

end Vive.C.Floating.Hosted
