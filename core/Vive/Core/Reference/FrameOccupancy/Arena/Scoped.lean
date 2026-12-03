-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Payload
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Persistence

/-!
# Typed arenas and scoped reservations

A `destination<T>@out` stores a cell index. Its declaration names the
view `out` that supplies the pool ID. Two views can name the same pool.
Two different pools can reserve the same index independently.

In `Vive.Core.Reference.Ownership.Arena.Scoped`, `Available` describes the
incoming slots and open stores. Each pool has at most one incoming
owner. Each ticket selects a reserved cell of its named view, and no
two tickets select the same cell. Passing an owner includes every
ticket held on its pool. The caller can retain other owners and
tickets when lending views. `available_iff` proves that this finite
condition is equivalent to the existence of a complete `Initial`
account including those unpassed credits.

`certify` reads the actual flow rows and the selected worker graph.
`Certificate.authorizedProvider` and `Certificate.authorized` derive
reservation authority at each step of serial and scheduled executions.
Their inputs are the valid initial slots, the typed arena store, sufficient
capacity for both live and pending values, and the provider contracts.
`Certificate.callable` covers both paths through the public Reference
runner on a completed call. `Completed` gives the declared exit, the
typed store and the caller's original external credits, conservation
of live and pending assets, and append-only release receipts.

`Ledger.unpassed` keeps a caller's outstanding reservation in its
original pool at its original index. `Certificate.lent` keeps a
published value there when the owner stays with the caller.
`Certificate.collectedInput` identifies the recovery instruction for an
incoming value when the declared exit consumes the owner.
`Certificate.delivers` covers a fresh pool and a signature without
owner parameters. These are properties of the reference instructions,
including the worker tree and its parked callers.
-/
