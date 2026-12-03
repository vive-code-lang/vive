-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Groups.Results
import ViveProofs.Scheduling.Admission.Declarations
import ViveProofs.Scheduling.Admission.Divergence
import ViveProofs.Scheduling.Admission.Horizon
import ViveProofs.Scheduling.Admission.Memory

/-! S-TASK-001 and S-TASK-002. The first profile recognizes a single
    ordered chain of launch decisions. Each real host execution
    produces a prefix of the authored worker names. After a
    denial, already running workers continue, and their effects
    appear in the final memory. The lexical interpreter with
    the observed decision at each launch computes the same
    result and memory, including the source continuation.

    Use `certifyFiles` or `certifyText` to check the resolved
    body and selected graph. `Catalog.completed` locates each
    decision in the actual visits. `files_iff` and `text_iff`
    state equality of the possible results over all host policies
    for an initial memory satisfying the interference plan.

    `Catalog.total_iff` and `Catalog.diverges_iff` relate finite
    source evaluations to actual termination and divergence.
    `Catalog.horizon` measures the worst-case number of scheduler
    turns for one invocation, with a tight bound for every
    combination of host choices and worker selections.

    `Groups.certifyFiles` and `Groups.certifyText` also recognize
    independent groups in conditional branches and consecutive
    helper calls. `Groups.Catalog.results` matches lexical results
    under subsets of the declared denials to all possible hosted
    outcomes. The proof projects the actual history onto chains of
    selected gate positions and checks each static case. -/
