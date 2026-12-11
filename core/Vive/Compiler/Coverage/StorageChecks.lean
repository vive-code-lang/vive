-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Check

namespace Vive.Compiler.Coverage
open Core Reference

/-- Each storage report checks the same graph. Force shared prerequisites
    only when a report needs them, retaining the first failed obligation. -/
structure StorageChecks (p : Checked) where
  loans : Thunk (Certification.Result (PLift (OctetLifetime.Covers p)))
  views : Thunk (Certification.Result (PLift (ByteOrigin.PhysicalPlan p)))

/-- Inlining the thunk would reduce `loans.get` below to a second call to `certify`. -/
@[noinline] private def octets (p : Checked) := Thunk.mk fun _ => OctetLifetime.certify p

def StorageChecks.ofGraph (p : Checked) : StorageChecks p :=
  let loans := octets p
  let views := Thunk.mk fun _ => do
    @ByteOrigin.withLoans ByteOrigin.Measure.bytes p (← loans.get).down
  ⟨loans,views⟩

end Vive.Compiler.Coverage
