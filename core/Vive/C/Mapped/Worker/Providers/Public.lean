-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Words
import Vive.C.Mapped.Worker.Providers

/-! Run the public word wrapper and the aggregate bodies selected
    in its precise translation unit, with a synchronous service.
    Both the worker and the wrapper retain its resulting state. -/
namespace Vive.C.Mapped.Body.Providers
open Scalar.Foreign (Service)

def worker (unit : TranslationUnit) (svc : Service σ) (fuel : Nat) : Mapped.Words.WorkerCall σ :=
  fun defs name cells st => (link unit defs).run Mapped.Words.vacant svc name cells st fuel

def public_ (product : Vive.C.Export) (svc : Service σ) (args : List UInt64) (dst : Scalar.Destinations)
    (caller : Scalar.Store) (st : σ) (fuel : Nat) (ranges : Views.Helpers := .specified) :=
  (Mapped.Words.invoke product (worker product.unit svc fuel) args dst caller st ranges).getD (.undefined,st)

end Vive.C.Mapped.Body.Providers
