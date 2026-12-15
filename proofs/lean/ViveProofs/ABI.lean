-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Publication
import ViveProofs.ABI.BorrowedOwners
import ViveProofs.ABI.Tuple.Services.Closed
import ViveProofs.ABI.Aggregates
import ViveProofs.ABI.Aggregates.Disposal
import ViveProofs.ABI.Aggregates.Signed
import ViveProofs.ABI.Mapped.Host.Profile
import ViveProofs.ABI.Mapped.Vectors.Destructor
import ViveProofs.ABI.Mapped.Owners.Receipts
import ViveProofs.ABI.Resources.Sites.Public
import ViveProofs.ABI.Resources.Aligned.Public
import ViveProofs.ABI.Resources.Invocations
import ViveProofs.ABI.Resources.Threaded.Public
import ViveProofs.ABI.Mapped.Owners.Words.Receipts
import ViveProofs.ABI.Packages.Emission

/-! # Public native calling conventions

`ABI.callable_exit` connects the wrapper prepared by the native compiler
to its result publication plan. `Packages.assembled` relates a host recipe to
the wrapper and companion definitions in the generated C unit.
`Vive.Compiler.ValueABI.Rendered.verify` checks a complete word wrapper and its worker in the issued C unit.
`Tuple.source_to_c` and `Tuple.c_to_source` relate its published results
to the original graph when the optimizer link succeeds.
`Mapped.certifyFiles` takes a C application mapping and the captured
files. `Mapped.Export.allows` checks the wrapper's ordered root and
count guards and its interval policy against a certified runtime
header. `Mapped.Export.refusal`, `.invoke` and `.stores` describe the
effects on each side of its call to a supplied worker.
`Aggregates.inspect` checks automatically stored word records and
resources in a worker group. `Aggregates.agreement` includes the
ordered transfers of member values through helper calls.
`Aggregates.Providers.source_to_c` and `c_to_source` include the final
state of every synchronous word service and the optimizer link.
`Mapped.Bodies.certifyFiles` attaches the parsed worker and each
called helper. `Mapped.Bodies.packet_iff` equates the entire public
reply with the selected Reference result at each budget, under the
application’s representation of its records, arrays and bytes.
`Mapped.Host.certifyFiles` checks the same unit against the public
Reference entry. `Host.witness?` relates physical input storage to
`HostInput` values. `Host.packet_iff` proves the replies of the C
wrapper and `runHostObserved` agree on those inputs.
`Mapped.Host.certifyGenerated` applies to the default C layout.
`Export.declarations` locates each required member declaration in
the unit and its public header, including recursively reached
records. `Host.verifyFiles` also tries a checked optimizer link,
and `Host.answers_iff` compares finite replies with independent
budgets. `Host.linked_answers_iff` executes the selection, count
and range helpers from one checked runtime header. The coverage report uses `renderedHost`. -/
