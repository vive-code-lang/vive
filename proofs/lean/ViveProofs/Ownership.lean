-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Forwarded
import ViveProofs.Ownership.Termination.Models.Transfer
import ViveProofs.Ownership.Termination.Propagation.Builtin

/-! # Ownership

`Vive.Compiler.Correspondence.Frame.Contract.returned` projects the
checked exit onto the source ports, including retained and anchored
references. The termination modules analyze calls on supplied storage. -/
