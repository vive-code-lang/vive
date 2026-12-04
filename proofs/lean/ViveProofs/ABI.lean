-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Publication
import ViveProofs.ABI.Routes
import ViveProofs.ABI.Exports
import ViveProofs.ABI.Tuple.Services.Closed
import ViveProofs.ABI.Document
import ViveProofs.ABI.Aggregates
import ViveProofs.ABI.Aggregates.Public
import ViveProofs.ABI.Mapped.Host.Profile
import ViveProofs.ABI.Mapped.Vectors.Destructor
import ViveProofs.ABI.Mapped.Owners.Receipts
import ViveProofs.ABI.Resources.Sites.Public
import ViveProofs.ABI.Resources.Aligned.Public
import ViveProofs.ABI.Resources.Invocations
import ViveProofs.ABI.Resources.Threaded.Public
import ViveProofs.ABI.Mapped.Owners.Words.Receipts
import ViveProofs.ABI.Packages.Execution

/-! # Public native calling conventions

`ABI.callable_exit` connects the wrapper prepared by the native compiler
to its result publication plan. `Inputs.certify` checks the recursive
input domains, tags and padding on both the Reference procedure and the
worker graph prepared for native export. `Routes.both` certifies the
Core texts emitted for inline and shared Surface calls against the
same nominal layout. `Packages.host` compares a package host recipe
with its declared public entry contract. `Packages.emit` checks the
complete resulting C wrapper and proves its input and destination tests
before the worker call and its publication afterward. `Inputs.Prepared.render`
checks a complete word wrapper and its worker in the issued C unit.
`Tuple.source_to_c` and `Tuple.c_to_source` relate its published results
to the original graph when the optimizer link succeeds. For a package
member, `Packages.Emitted.attach` proves the same correspondence for
the external definition or the selected inline header body.
`ValueABI.Results.postflight` checks the encoding of every successful
result. `Tuple.direct_encoding`, `Tuple.optimized_encoding` and
`Packages.Call.canonical` transfer it to the actual C return or stores.
`Document.certifyFiles` resolves the captured source and the C export.
`Document.files_iff` equates the lexical interpreter's result with the
full packet published by that export, including ordinary refusal.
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
