-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Preservation

/-!
# Termination of a declared resource invocation

`ViveProofs.Ownership.Termination.intrinsic` checks the authored
request protocol. Success means that for any nondeterministic
partial supply, divergence requires a finite lexical prefix
ending at an opaque procedure that itself diverges.
`Intrinsic.external` gives the converse as well.

`client` uses the actual supplied responses when checking local
termination. A positive pop decreases the receiver’s initialized
length. For a deque the rank counts occupied indexed cells in
the receiver’s first field, including across a forwarding helper.
Its captured public reply provides the rank if the client
restores that receiver for the next visit. `Relative.external`
again identifies possible divergence with a reached supplier.

`check` additionally checks each such procedure in the supplier
interpretation reconstructed from the source documents. A
`Normalized` proof excludes all infinite serial runs of the
declared invocation under every policy, input and native oracle.
`Normalized.deployed` transfers it to the compiled invocation
given the text correspondence certificate, its declared inputs
and a typed native supply. Runs can still refuse, fault or block.

`Models.check` derives termination under a list of explicit
input requirements. Each item names a public role and the
collection representation it must hold. For word vector
append these are the receiver and donor, each an ordered
word array with length ≤ capacity < 2⁶⁴. The proof uses
the library’s reservation and transfer model, then checks
every reached lexical request against its callee's premise.
`Models.Certificate.deployed` adds these input requirements
to the ordinary text correspondence premises. A hash map
requires the library’s exact placement and load invariants,
distinct keys and probe reachability. A deque carries an ordered
ring with a valid head and capacity. A set carries distinct keys,
consistent bucket and free-list paths, and its bounded storage
size. `Models.catalog` also proves strong normalization for every
request of a checked library catalog rule. A word position
carries any unsigned 64-bit payload. Constructor and
mutation contracts can establish these conditions within
a client. An empty list gives an unrestricted `Normalized`
proof. `Models.verified` also tries model proposals on the
rekeyed deployment and transports each accepted proof
through the independent text-level supplier correspondence.
`Models.Certificate.requirements` encodes the checked
positions and representations for a coverage report.

The checks derive a finite call hierarchy. Within a recurrent
lexical phase a checked strict bound and restored unit increment
give a decreasing natural number. The supplier check follows feasible
instruction successors and validates cyclic paths by a rank.
A buffer drain uses the number of initialized cells, shortened
at a successful take and preserved through intervening steps.
Guarded word loops can rank by the value of a decreasing
counter or its distance from 2^64. For raw suppliers
with more complex control, `Propagation.prove` starts with
arbitrary arguments at the invoked arity. It checks the
possible branches through partial word, slot and field
facts, including the occupied positions of sparse arrays,
the tag of a constructed variant, and the precise progress
of a validated UTF-8 window. It constructs a termination
proof when every reachable branch closes within the search
bounds. These bounds control proof discovery.

`Models.Produced.discover` derives a family of structural
states for a private resource from its constructor's
successful results. It checks each consumer on the same
family and verifies the handoff through the lexical
request sequence. The resulting root proof requires no
external representation hypothesis. `Models.Delegation`
also covers guarded wrappers when the forwarded roles
retain their original contents before a library request.

`Models.InputTypes.residual_iff` uses declared input types to
discharge word positions, including nested fields and references.
`Models.Certificate.deployedTyped` requires only the residual
facts in addition to the ordinary correspondence assumptions.
`Models.preserved` takes a requested list of representations
on each exit, infers sufficient inputs and checks those public
postconditions together with termination. `Models.collections`
selects the collection positions that the signature makes live.
`Models.Preservation.deployed` proves the requested facts for
the compiled worker's public output on either exit.
-/
