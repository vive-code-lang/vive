-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Shared.External.Program
import Vive.C.Scalar.Tuple

/-! A tuple wrapper with synchronous providers. Each worker borrows
    the result slots directly. The host state produced by a provider
    persists even if the enclosing call subsequently refuses. -/
namespace Vive.C.Scalar.Shared.External.Tuple
open Scalar.Foreign (Service)

def invoke (defs : List String) (a : TupleAdapter) (w : Worker) (svc : Service σ) (xs : List Int)
    (dst : Destinations) (caller : Store) (fuel : Nat) (initial : σ) : TupleResult × σ :=
  match a.start w xs dst caller with
  | .error done => (done,initial)
  | .ok values =>
    let (state,final) := run defs svc fuel (activate w values,initial) (Worker.physical defs)
    (a.finish dst caller (leave w state),final)

def call (defs : List String) (svc : Service σ) (xs : List Int) (dst : Destinations) (caller : Store)
    (fuel : Nat) (initial : σ) : TupleResult × σ :=
  match defs.getLast?.bind Parser.Tuple.parse with
  | none => (.undefined,initial)
  | some a =>
    match Worker.physical defs a.target with
    | none => (.undefined,initial)
    | some w => invoke defs a w svc xs dst caller fuel initial

end Vive.C.Scalar.Shared.External.Tuple
