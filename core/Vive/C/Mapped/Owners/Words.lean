-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Owners.Execution
import Vive.C.Mapped.Worker.Words

/-! Invoke the complete public word wrapper with a managed
worker. The checks precede the first allocation. Results
cross the boundary only after a successful worker return. -/
namespace Vive.C.Mapped.Owners

def vacant : Body.Space := ⟨fun _ => 0,fun _ _ => none,fun _ => none⟩

def worker (api : Helpers) (alloc : Allocator) (words : Scalar.Helpers) (fuel : Nat) : Mapped.Words.WorkerCall Ledger :=
  fun defs name cells l => Owners.run api alloc words vacant defs fuel (Body.start defs name cells,l)

def words (product : Vive.C.Export) (xs : List UInt64) (dst : Scalar.Destinations) (caller : Scalar.Store)
    (alloc : Allocator) (fuel : Nat) (api : Helpers := .specified) (numbers : Scalar.Helpers := .specified) (ranges : Views.Helpers := .specified) :=
  Mapped.Words.invoke product (worker api alloc numbers fuel) xs dst caller {} ranges

end Vive.C.Mapped.Owners
