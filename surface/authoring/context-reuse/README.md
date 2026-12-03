# Dependency delivery: batching wins this screen

Use the [editing guide](../../EDITING.md) to retrieve a function and its callees.
This study compares ways to deliver the same sources across a sequence of reads.

The 2.15x unique-source forwarding result does not establish 2x task efficiency.
This screen charges protocol cards, requests, revisions and complete source
delivery across five frozen traces. It gives Surface and Core the same snapshot,
batch, delta and ordinary Git patch choices. No cache was installed.

The [protocol](PROTOCOL.md), traces and cards were frozen at `f29cb92c`, before
the calculator at `50b41b91`. Execution at `5cae6821` passed all **100 treatments**,
**64 real source-checker calls** and three corrupt-view controls. Core checker
executables came from `a83ac44d`; this is not fresh native execution. Original
program behavior remains qualified at the revisions retained in the
[source study](../modules/forwarders/README.md).

## Count the best complete treatment

Each row selects the least expensive whole trace independently for Surface and
Core. Code layout remains fixed within that trace. Counts include every repeated
card after context loss, plus the exact serialized requests and replies.

| Trace | Winning treatment | Surface / Core, cl100k | Surface / Core, o200k |
| --- | --- | ---: | ---: |
| One cold client | Flat source snapshot | 246 / 236 (1.042x) | 249 / 239 (1.042x) |
| Eight clients, one session | Modular segment batch | 486 / 768 (0.633x) | 490 / 771 (0.636x) |
| Eight separate cold sessions | Flat source snapshots | 1,973 / 1,866 (1.057x) | 1,997 / 1,894 (1.054x) |
| Shared body edited halfway | Modular segment batches | 656 / 933 (0.703x) | 660 / 937 (0.704x) |
| Prior context lost halfway | Modular segment batches | 735 / 1,002 (0.734x) | 741 / 1,008 (0.735x) |

Segment batching has favorable knowledge of the entries needed before the next
edit/reset. The full-project batch control is also retained. Do not compare an
unneeded whole-project Core response with a narrowly selected Surface response.
The best warm result is about **1.58x**, short of the minimum 2x target even before
language teaching, reasoning, repair and provider-specific framing.

## Why a new stateful cache is not justified here

For the warm eight-client trace, direct-forwarding Surface costs 486/490 tokens
with batching, 1,207/1,235 with file deltas, and 2,124/2,138 with ordinary Git
patches. Deltas beat repeated individual forwarding snapshots but lose to the
stronger batch control. That result concerns these small programs and traces;
it does not rule out deltas for large files, repeated edits or unpredictable reads.

The receiver reconstructs each exact file map and verifies its ordinary Git blob
revision. A wrong base, omitted changed dependency and omitted required file all
reject. A context reset requires a new complete view even if the producer remembers
the old source. Views are read-only: removed paths leave the snapshot, never the
working tree. The shared edit swaps the two ordinary error causes without changing
the public API, so API-only delivery cannot substitute for its body.

These are packet and source-admission checks, not an implemented cache, a model
comprehension study, an interrupted-read proof or a whole-agent benchmark. Both
tokenizers are from tiktoken 0.12.0. All cards and exchanges remain in the
[retained report](../../../docs/spec/results/surface-context-delivery.json).

## Reproduce and continue

Use the study revision `5cae6821`. The counter compares its client sources
byte for byte against the original qualified revisions before it counts any
requests. Later edits to the clients fail that comparison. From the root of a
clean checkout with the study history available and the pinned Lean toolchain
on `PATH`, build the checker and run the counter. Inspect `report.json` for
the checked sources and the cost of each trace.

```sh
run=$(mktemp -d)
python3 -m venv "$run/venv"
"$run/venv/bin/pip" install -r surface/authoring/requirements.txt
(cd core && lake build vive)
"$run/venv/bin/python" surface/authoring/context-reuse/screen.py \
  --output "$run/report.json" --core-tools-built-from "$(git rev-parse HEAD)"
```

Preserve the original source qualification; a source check at a later revision
does not relabel earlier native evidence. Continue the
[language and teaching-cost work](../modules/forwarders/NEXT.md), using ordinary
batched reads as a control. Prioritize repeated authoring obligations over another
delivery format for this workload. Keep single-client losses and independent
behavior tests in every later comparison.
