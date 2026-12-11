# Writing a .vive program

Start with [handoff.vive](handoff.vive). Its parent allocates two buffers,
gives one to each child, and waits for both to return. You can see who
releases each buffer by refusing the second allocation.

Use the [pinned Lean toolchain](../README.md#try-it). From the repository
root, run the refusal case. Lake builds the interpreter on first use.

<!-- vive:run -->
```sh
cd core
lake exe vive run examples/handoff.vive --deny 1 0
```

```json
{
  "status": "err",
  "rows": [
    {"word": null, "saved": [], "receipts": [0], "next": 1, "bank": 0},
    {"word": null, "saved": [], "receipts": [], "next": 0, "bank": 1}
  ]
}
```

`--deny 1 0` refuses the first allocation in bank 1 (`scratch`).
Execution jumps to `drop_packet` before either child starts. The parent
releases `packet` and returns `"status":"err"` with receipt lists `[0]`
and `[]`. The interpreter exits successfully because execution reached
a declared outcome.

Stay in `core/` for the rest of the guide. Check the executable contract
and run again with both allocations allowed.

```sh
lake exe vive check-exe examples/handoff.vive
lake exe vive run examples/handoff.vive
```

`check-exe` prints `checked executable entry and exits`. The run reports
`"status":"ok"` and both rows have `"receipts":[0]`. Each child released
the first allocation in its own bank.

## Read the procedure contract

The parent declares `proc main in packet scratch ok - err -`. The two bare
names start vacant. Each `-` requires the parent to leave both vacant at
that exit. A child declares `in buffer:owner ok - err -`. It must consume
the incoming buffer on success and on refusal. Follow the two paths out of
`store` in `write_packet` to see where each path releases it.

Each instruction occupies one line. A label names a destination.
`else failed` gives the refusal destination and continues on the next line
on success. `-> done failed` names both destinations. In `fork write_packet
write_scratch with packet -> done failed`, the left child takes `packet` and
the right child takes the remaining `scratch`. The parent resumes at `done`
if both succeed. The checker infers what each slot holds at each label and
checks that every reachable return satisfies its contract.
[Procedure syntax](../spec/SPEC.md#procedures-contexts-and-control) · [Operation reference](../spec/SPEC.md#operations-and-outcome-edges) · [Calls and loans](../spec/SPEC.md#calls-partitions-and-loans)

## Programs to run

Use `lake exe vive run examples/FILE.vive` for the following programs. For
the frame examples, `rows` follows the order of slots in `main`. A typed
scalar entry reports its answer in `result`.

| Example | What to look for |
| --- | --- |
| [split-view.vive](split-view.vive) | Two children store through disjoint windows of one buffer. The second child's index 0 is the parent's index 1. The parent reads 11 there. |
| [dispatch.vive](dispatch.vive) | The tag selects a writer. The last row contains 7 by default and 11 with `--branch-false`. In [dispatch-miss.vive](dispatch-miss.vive), tag 99 misses, so the parent releases the buffer and returns `err`. |
| [chain.vive](chain.vive) | The walk marks nodes 1, 4, 2 and 3 before reaching 4 again. The digest and count in rows 2 and 3 (zero-based) are 284 and 4. |
| [collections.vive](collections.vive) | The word vector grows, pops 73 and releases its buffer. The program tests the popped value and returns `ok`. |
| [owned-records.vive](owned-records.vive) | Moving a record through a [vector](../std/owned-vector.md) preserves its owned payload. The result is 42. |
| [owned-collections.vive](owned-collections.vive) | The program edits a packet in a deque, moves it into a map and retrieves it. The result is 42. See the [collection APIs](../std/owned-collections.md). |

To see how a single field list defines a record, a lookup table and
its inverse, run `lake exe vive run examples/byte_pixels.vive demo`.
The [program](byte_pixels.vive) decodes and re-encodes the RGB332
color 213.

Run `lake exe vive run examples/page_log.vive demo` to compare two
strided walks. The [program](page_log.vive) counts pages containing
the starting addresses and writes both counts to an existing row.
It returns 32, the difference between 48 and 16 pages.

## Call a library procedure

Use `check` to validate a library's declarations and `check-exe` to validate
a standalone entry. For example, [owner-result.vive](owner-result.vive) may
return an owner to a library caller. Its `main` fails `check-exe` because
the standalone host expects that owner to have been released.

[read-span.vive](read-span.vive) has a callable `query` with five input words.
Pass them in declaration order to the [reference runner](../tools/native.md).

```sh
lake exe nativeC reference examples/read-span.vive query 0 1 1 3 0
```

The first two inputs build `[0,1,8,13]`. Start 1 and count 3 select
`[1,8,13]`. Mode 0 uses the first word of the span as a relative index,
so the result is 8. For two simultaneous windows, see the
[checked range pair](checked-range-pairs/words.vive) and
[its bounds and separation rules](../spec/SPEC.md#two-mutable-children-of-one-buffer).

## Resource libraries

A file declares its own imports. A relative `.vive` import brings in
procedures. The named libraries below let `main` request capabilities from
the host. A fork partitions those capabilities between its children, and
each child must satisfy its own exit contracts.

| Import | Entry grant | Obligation at either exit from `main` |
| --- | --- | --- |
| `channel` | `@tx`, `@rx` or both | Close each granted end. An omitted end starts closed. [Relay](relay.vive) |
| `publication` | `@pub:root` | Split the root between writer and reader, and return `@pub:observed`. [Service](service.vive) |
| `transaction` | `@txn:fresh` | Return `@txn:settled` with one receipt. Reconcile an uncertain submission before finishing. [Settlement and cursor guide](defradb/README.md) |

```sh
lake exe vive run examples/service.vive --lost-ack
lake exe vive run examples/service.vive --cancel
```

Both runs report `channel.received` of `[713]` and `publication` of 29.
With a lost acknowledgment, reconciliation confirms one application and
a `finish` receipt. With cancellation before submission, the receiver
records zero applications and an `abort` receipt. For a C executable with
the same observations, use the [native build recipe](../tools/native.md#standalone-programs).
For a protocol defined in ordinary Core, see the
[resource library and host adapters](../std/resource.md).

## Read a checker diagnostic

Run `lake exe vive check examples/double-release.vive`. Expect exit 1 at the
parent's `release packet` because the child already consumed it. Compare
[handoff.vive](handoff.vive), where the parent releases the packet only if
it still holds it. Other diagnostic examples isolate a
[missing bounds-failure edge](unhandled-bounds.vive),
[a receive into an occupied slot](relay-overwrite.vive) and
[a second submission during reconciliation](service-retry.vive).

## Explore host calls and proofs

- [Owning Rust values](host_owned/README.md) shows what the caller receives when a container operation refuses after consuming one of two inputs.
- [Sibling callback faults](sibling-fault-receiver/README.md) and [joined workers](joined-sibling-fault-receiver/README.md) trace cleanup across a fault. Each guide links to the original measurements and names the compiler used.
- [Recursive workers](recursive-workers.vive) pass byte windows and owners through nested joins. [Joined worker semantics](../spec/SPEC.md#joined-workers-in-typed-storage)
- Use the [file loader](../Vive/Compiler/Load.lean) or [in-memory entry points](../Vive/Compiler/Check.lean) to obtain a checked graph. [check-service.lean](check-service.lean) compares the service's scheduler projection with its Lean witness. [check-low-level.lean](check-low-level.lean) supplies resolved instructions directly. [check-interleaving.lean](check-interleaving.lean) exercises schedules for joined workers. After `lake build`, run a fixture with `lake env lean examples/check-service.lean`. [Proof boundaries](../spec/SPEC.md#formal-model-and-proof-boundaries)
