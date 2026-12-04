-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Source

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

The checks derive a finite call hierarchy. Within a recurrent
lexical phase a checked strict bound and restored unit increment
give a decreasing natural number. The supplier check follows feasible
instruction successors and validates cyclic paths by a rank.
A buffer drain uses the number of initialized cells, shortened
at a successful take and preserved through intervening steps.
-/
