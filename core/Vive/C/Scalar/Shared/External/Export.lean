-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Shared.Entry
import Vive.C.Scalar.Shared.External.Program
import Vive.C.Export

/-! Run a complete parsed public C wrapper with a synchronous
    provider and shared pointers for every internal call. -/
namespace Vive.C.Scalar.Shared.External
open Scalar.Foreign (Service Trace Host)

abbrev ExecutionWith (texts : List String) (host : Host σ) (read : Worker.Resolver)
    (src : State) (st : σ) (ok : Bool) (heap : Store) (final : σ) :=
  Trace (dispatch texts read) host src st (.returned ok heap) final

def serve (texts : List String) (read : Worker.Resolver) (a : Adapter) (w : Worker)
    (service : Service σ) (xs : List Int) (dst : Nat) (caller : Store) (fuel : Nat) (start : σ) : Status × σ :=
  match a.start w xs caller with
  | .error status => (status,start)
  | .ok values =>
    let (out,final) := run texts service fuel (activate w values,start) read
    (a.finish dst caller (leave w out),final)

def runExport (u : C.Export) (service : Service σ) (xs : List Int) (dst : Nat) (caller : Store)
    (fuel : Nat) (start : σ) (read := Worker.resolve u.unit.definitions) : Status × σ :=
  let texts := u.unit.definitions
  match texts.getLast?.bind Parser.parseAdapter with
  | none => (.undefined,start)
  | some a =>
    match read a.target with
    | none => (.undefined,start)
    | some w => serve texts read a w service xs dst caller fuel start

end Vive.C.Scalar.Shared.External
