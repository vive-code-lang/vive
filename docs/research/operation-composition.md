# Composing a complete operation without erasing its outcomes

Status: next independent source-boundary holdout, not a new language feature.
This extends the [owned-read contract](operation-contracts.md) and
[reviewed callable boundary](operation-source-boundary.md). It does not replace
their histories, weaken the other resource profiles or reopen SSH as the sole
resource example.

The qualified Surface experiments can consume a target receipt and return backing
with a late-ack duty, or settle a late acknowledgement and recycle its identity.
A useful caller also needs to compose these steps while preserving each possible
outcome. A smaller source fragment is insufficient if joining it to the next
fragment requires an uncounted Core adapter.

## First complete client

Inputs are one exact slot view, a `Read<Both>` duty, one target receipt and one
independently supplied acknowledgement receipt. The client tries target
completion, then acknowledgement, then identity reuse. Its policy returns the
backing to its caller after target completion; it does not silently discard data.

| Observed path | Live obligations returned to the caller | Backing access | Identity |
| --- | --- | --- | --- |
| Target receipt is stale | `Read<Both>` and the unused acknowledgement receipt | Still inside the pending operation | Not reusable |
| Target matches; acknowledgement is stale | Returned backing and `LateAck` | Caller may use the returned backing | Still awaiting acknowledgement |
| Both receipts match; generation has room | Returned backing and `Ready` | Caller owns the backing | Reusable at the next generation |
| Both match; generation is exhausted | Returned backing | Caller owns the backing | Retired, never wrapped |

The exact slot view remains live on every path. A consumed receipt is not the
same thing as a discharged operation duty. Keep the original target/ack ordering,
stale-event and allocation-denial mutation controls when this client is lowered.
Use the scripted Core fixture's full-word generation bound for this source
holdout; the earlier correlated-tag model deliberately has a different bound.

## Two current boundaries

1. **Later inputs:** the current private tree derives its incoming frame from the
   initial provider operation. That operation has no acknowledgement input, so a
   separately supplied later receipt cannot be invented by a nested call. A
   test-only checked wrapper can expose the missing incoming role, but its source
   and context must be charged to both alternatives. It is not a free prelude.
2. **Heterogeneous outcomes:** even with that wrapper, the nested paths above do
   not have one identical outer success frame. Current nested returns retain the
   initial outcome and require complete live membership at every leaf. Mapping
   all four outcomes to one word would lose resource custody. Dropping `LateAck`
   or pending reads is not an available repair.

These are intended refusals of the present profile, not reasons to weaken its
checker. The [frozen source cases](../../surface/tests/operations/whole_read/cases.json)
separate the missing-input boundary from the unequal-frame boundary. At matching
source/tools `a99a3189`, four actual provider queries through both engines preserve
both intended source refusals. The checked wrapper adds only the extra retained
acknowledgement input; it does not make unequal terminal frames acceptable.
The [retained report](results/operation-composition-boundaries.json) is boundary
evidence only. None of the four desired whole-client outcomes has been executed
through this proposed Surface client.

The replay at `ad5db659` retains the same queries and refusals, and adds
[source-located frame details](results/operation-frame-diagnostics.json): the
earlier return retains `next:Ready@slot`, while the retirement return does not.
The diagnostic identifies both locations and the differing typed obligations;
it does not recommend dropping a duty. This is experimental repair context, not
evidence of lower agent cost or a newly supported outcome representation.

## Decisions to test before notation

- Compare explicit outer incoming roles inferred from checked uses with a typed
  boundary. A misspelled local must not silently create an extra caller input.
  Every unused incoming duty must survive the appropriate refusal path.
- Compare ephemeral linear alternatives with continuation regions. Each outcome
  must carry its own complete roles, exact anchors and transfer obligations.
  Neither a copyable scalar sum nor a boolean status is a substitute.
  A lexical continuation could be expanded into a caller's checked graph without
  storing a linear sum, but this is a hypothesis: quantify code duplication,
  recursion/module restrictions and complete caller obligations before adopting it.
- Ask Core's owners which existing checked representation can preserve those
  alternatives. Its ordinary two-exit call profile, separate System models and
  fork studies must not be treated as interchangeable ABIs.
- First qualify a concise, independently authored Core control and the actual
  Surface-to-Core path. Include all wrappers, dispatch, helpers, result handling,
  source maps and context in both counts. Compare retained deployment bytes and
  compiler work if a representation adds tags, closures or duplicated bodies.
- Preserve refusal, generation exhaustion, duplicate/stale receipts and early
  reuse counterexamples. A positive path must also demonstrate progress; rejecting
  every operation is not success. Physical I/O and quiescence remain adapter work.

This is S1/S5 follow-up, with S3 token and reliability gates still open. It does
not block the already bounded nested-admission work, authorize a new runtime or
grant permission to modify Core's active implementation. The current public
specs and the coordinated admission proposal remain the authority.
