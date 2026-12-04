-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Client
import ViveProofs.Scheduling.Admission.Dynamic.Infinite
import ViveProofs.Scheduling.Admission.Dynamic.Enumeration.Correctness
import ViveProofs.Scheduling.Admission.Dynamic.Deadline.Horizon
import ViveProofs.Scheduling.Admission.Paths.Infinite
import ViveProofs.Scheduling.Admission.Declarations
import ViveProofs.Scheduling.Admission.Divergence
import ViveProofs.Scheduling.Admission.Paths.Horizon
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
    selected gate positions and checks each static case.

    `Paths.certifyFiles` and `Paths.certifyText` distinguish
    invocations by the call-site tokens on their lexical paths.
    Each visit to a shared helper from a different path receives
    its own decision. `Paths.Certificate.results` compares this
    source model to the original scheduler under dynamic policies.
    `Paths.Certificate.actual` also gives the chronological
    decisions and the lexical refusal set for an actual run.
    `Paths.evaluate` lists the possible results with their final
    memories when each path policy completes. `Certificate.evaluated`
    proves that list exact. Repeated visits through the same path,
    such as a loop over one call site, require a further argument
    that its decisions agree.

    `Paths.Certificate.total_iff` relates finite enumeration
    to a scheduler deadline that suffices under every policy.
    The bound is necessary on schedules with distinct ticks.
    `Paths.Certificate.horizon` measures it from a single probe
    schedule per pattern. `measured_iff` proves the probe
    succeeds exactly when its schedule reaches that bound.
    `Paths.Certificate.diverges_iff` gives an infinite live
    scheduler run exactly when the source never finishes all
    choices. One bit per consecutive turn realizes such a run.

    `Dynamic.Script` indexes decisions by conditional launches.
    `prefix_iff` and `diverges_iff` prove this representation
    captures every reachable state and infinite path of the
    actual hosted graph, including repeated visits to a gate
    and provider waits. `same_ticks` preserves the given schedule
    when its timestamps are distinct.

    `Dynamic.source` reads a fresh bit at each lexical launch.
    `Dynamic.Sequential.evaluate_iff` relates its results and
    residual stream to execution of a graph with an explicit
    provider at each discretionary gate. The other instructions
    retain their positions. `Sequential.ready` proves progress
    in the unbounded lexical transition system. `Sequential.serial_iff`
    then recovers the original serial graph with a fresh decision
    on each discretionary launch. For this theorem the original
    worker graph is closed.

    `Dynamic.Workers.left_iff` relates the same lexical model
    to decisions in the actual left-priority task scheduler.
    `Workers.realized` recovers a time-indexed host admission
    function issuing all decisions of a completed execution.

    `Dynamic.certifyFiles` and `Dynamic.certifyText` additionally
    check that each fork has an arm whose descendants issue no
    conditional launches. This allows the other arm to ask for
    more decisions, including through recursion and iteration.
    `Dynamic.Certificate.results` equates lexical and hosted
    results over every policy and order. `exact_iff` gives a
    sharp threshold, complete output, memory and residual stream
    on every worker order for each fixed choice stream.

    `Dynamic.Certificate.diverges_iff` and `forever_iff` equate
    infinite lexical runs with live hosted executions for that
    stream on all worker orders. `possible_iff` quantifies over
    the real host voters. `safe_iff` and `total_iff` transfer
    arbitrary postconditions on the packet and complete memory
    between the source and the hosted scheduler.

    `Dynamic.History.actual` recovers the chronological list
    of named lexical requests in an actual run. Each position
    matches the vote and its effective grant at a concrete
    activation, with the timestamp and both ends of the visit.
    `History.reports_iff` equates possible outcomes for one
    exact list of votes. `History.Capture.unique` proves the
    names and outcome are determined by that list.

    `Dynamic.Enumeration.collect` evaluates the source decision
    tree. `histories` and `results` give its exact relationship
    to the actual host. `total_iff` equates total correctness
    with a finite table satisfying the postcondition. Failure
    at every budget is equivalent to some actual infinite run
    (`diverges_iff`), by finite branching of the launch choices.

    `Dynamic.Deadline.horizon` then measures the precise
    worst-case turn count on the original worker graph for
    all independently varying requests. `measured_iff` proves
    this succeeds at some source budget iff the timed probe
    reaches the universal deadline and inputs are aligned.

    `Dynamic.External.source` keeps a supplier’s state and
    a launch stream independently. `result_iff` preserves both
    across lexical and selected serial returns. `pending_iff`
    pairs exact requests before the provider answers, including
    their prepared frames, memory and prior supplier state.
    `blocked_iff` and `infinite_iff` distinguish unanswerable
    requests from infinite sequences of successful transitions.

    `Dynamic.External.client` validates a task caller and
    supplied library from their respective documents. Every finite
    lexical response with bounded probe fuel yields an actual
    hosted run (`Translation.realized`). `evaluate_iff` proves the
    source fuel and per-request attempt budget suffice for every
    terminating execution. `word_run` discharges all supplier
    obligations using a matching staged word ABI.

    `Translation.word_results` characterizes all actual outcomes
    when checked worker effects commute and services are
    confined to the parent. `word_unbounded` characterizes
    possible infinite execution by lexical divergence or a
    reachable provider that waits on every poll. Both results
    quantify over arbitrary worker orders and grant policies. -/
