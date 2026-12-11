-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Single
import Vive.Core.Reference.BankLifetime.Birth.Session
import Vive.Core.Reference.BankLifetime.Unsaved.Schedule

/-!
# Retained locators and the Core scheduler

The executable checks live under `Vive.Core.Reference.BankLifetime`.
Import its `Reader` module for `Linked.certify`, `Birth.Plan` for
`Birth.Supports` or `Unsaved.Analysis` for `Unsaved.BeforeSave`.
This module collects their scheduler proofs.

VC-006 gives a weak locator meaning through a realm and a current owner.
`BankLifetime.capture` observes the same physical row that `runBank`
passes to `System.exec`. `has_iff` recovers the actual slot, token and
array needed by the ordinary instructions. The realm comes from the
observer. Access rights still come from the checked operation.

`Issuer.issued` relates a concrete allocation to its bank generation
and the scheduler's receipt table. `Locates.move` follows that identity
to its new slot. `Locates.store`, `Locates.reserve` and `Payload.step`
describe the array and extent after an edit. `Retired.reuse` applies to
a generation strictly below the bank's next cursor. The relation
`Issued.past` establishes this premise for scheduler allocations.

`Single.Program` checks the direct instructions and branch targets of
one procedure. `Single.Program.prefix` starts with a host frame that has
no unstamped top-level owners and with disjoint argument and private
bank names. At any successful schedule prefix, `Single.Prefix.identity`
proves that another resolution of a captured locator reaches its original
token with at least its original extent. `Single.Prefix.release` rules
out all later resolutions after the corresponding release. The profile
includes loops, copies, views, save/restore and protocol waits.

`Linked.Covered.prefix` establishes the same invariant from the actual
scheduler boot for a linked graph, including nested calls, prepared
windows and joined workers. The analysis checks branch targets,
whole-slot transfers, callee arities and the instructions that produce
top-level owners. Forwarding a position removes its bank from the
parked caller's inventory until return. Private locals receive disjoint
ranges of names from the shared cursor.

`Linked.Session.through` says that two successful observations of
one locator imply continuous backing at every intervening schedule
cut, including a parked caller. The token stays the same and the
array extent can grow. `Linked.Covered.released` additionally uses
the ownership certificate and valid input account to relate rejection
to the actual global release log. `Linked.Covered.outputIdentity`
connects an observed prefix to the concrete budgeted report.

`Linked.certify` and `Linked.Certificate.prefix` also support open
arguments and explicit provider responses. `Linked.Tracked.observations`
isolates the only possible ambiguity between two matching observations.
A direct owner supplied at boot has epoch and cursor zero. Its bank's
first allocation can reuse epoch zero with the cursor advanced. The
earlier token then comes from the original argument position.
`ClosedInputs.ready` rules out that case from declared input layouts.
A provider's returned direct owner must retain its incoming token and
at least its incoming extent in the same parameter.

`Linked.Typed.Recorded.observations` uses the checked types of the
actual selected frames to justify aggregate and scalar transfers whose
destinations have non-owner layouts. Ordinary and fault-unwind frame
certificates establish these types from the input contract.

The plan for `Birth.Session.through` checks that each introduction of
a direct owner uses a vacant formal or fresh local bank. The analysis
follows possible acquisitions backward along the control-flow graph,
including allocations and extractions from collections. The plan
checks every edge and each worker continuation. Calls can delegate
a reserved position to a callee, and moves can transfer an existing
owner once its introduction is complete. The proof tracks pending
introductions and current owners in every frame. `Birth.agrees` proves this table resolves
exactly the same physical locators as the executable frame tables.
`Birth.ordinary` and `Birth.unwind` initialize it from the typed entry,
including direct owner inputs. `Birth.Session.expired` rules out later
resolution after the owner has left all resident positions.

`Unsaved.BeforeSave.prefix` analyzes an entry whose reachable code
leaves every saved-word stack empty. Each restore then takes its
refusal continuation. This can rule out the allocation that would
otherwise follow a successful restore. In the differential example
`bench/optimizer/differential/replace.vive`, the `replace` entry starts
with empty stacks when booted independently. Its caller `main` saves
the length in an already issued bank before calling `replace`.
-/
