# Resource reuse: less repetition, still behind Core

The recovered three-client project uses **864 Surface tokens with one shared
library**, versus 1,068 in self-contained Surface files. The qualified direct
Core controls use **744/741 tokens** (cl100k/o200k). Sharing removes repeated
declarations, but this workload still misses the minimum 2x Surface/Core target.

These are visible development programs, not a held-out agent cohort. Read the
[receiver contract](PROTOCOL.md) and [source record](../../../../../docs/spec/results/surface-resource-reuse-source.json).

| Project prefix | Flat Surface | Shared Surface | Direct Core, cl100k / o200k |
| --- | ---: | ---: | ---: |
| Vector | 436 | 460 | 377 / 376 |
| Vector + push/pop | 754 | 664 | 554 / 552 |
| All three clients | 1,068 | 864 | 744 / 741 |

All comments, contracts, bindings and imports count. The 137-token bag counts
once per shared project. The exact seven peer source files are retained; no
flattening or source reconstruction was needed. The independent larger-of-two
packet's separate 166-token private-finalizer bag is not substituted or hidden.

Including complete Core provider/import files once gives **2,534/2,536** tokens
for the shared Surface project versus **2,414/2,413** for direct Core. Reading
each client with all its dependencies afresh instead costs **6,148/6,154** for
shared Surface versus **6,078/6,084** for flat Surface and **5,754/5,757** for Core.
Repeated cold retrieval can erase the apparent source-reuse gain. These are
source boundaries, not actual model consumption, execution time or binary size.

## What executed

The [Surface receiver](../../../../../docs/spec/results/surface-resource-reuse.json)
at `e498db48`, with Core tools built from `fbd418e1`, passes **1,136 Reference /
4,544 native observations**. All six flat/shared pairs emit identical Core and C
in each call strategy. Each program executes under Clang O0/O2, GCC O2 and Clang
ASan/UBSan; twelve sanitizer logs are empty. Six admitted wrong-policy controls
produce the expected counterexamples.

The original vector 32-case tape and independent larger-of-two 192-case tape are
unchanged. The push/pop 60-case tape is a newly frozen local receiver corpus,
not a recovered original peer tape. Checks include exact allocation attempts,
requested bytes, refusal outcomes, release counts and untouched trap outputs.

The [direct Core receiver](../../../../../docs/spec/results/surface-resource-reuse-core.json)
at `c8d216f1`, with the same tools, separately passes **284 Reference / 1,136
native observations**, three empty sanitizer logs and three admitted wrong-policy
controls. The vector control is unchanged; the other two are locally authored
Core clients. Their ordinary instructions and vector operations perform the real
work. They are not compiled Surface output or replacements with a precomputed
answer. Equivalent finite behavior does not establish equivalent opaque public
APIs, arbitrary provider policies or a native correctness theorem.

During Core authoring, the first probe attempted to consume a scalar argument
that its successful return contract retained. Core correctly refused it. The
qualified source copies that scalar into a consumed local. Two prematurely
launched receivers stopped on the dirty-source guard before any compiler or
execution command; both failed reports remain separate in the Core record.
Neither an admission repair nor a preflight failure counts as a passing run or
as free whole-agent work.

Counting revision `9890c896` validates the records and requires counted files to
equal their execution revisions. No new native execution is implied by counting.

```sh
python3 surface/tests/collections/opaque/accounting/evidence.py \
  --check docs/spec/results/surface-resource-reuse.json
python3 surface/tests/collections/opaque/accounting/evidence.py \
  --check docs/spec/results/surface-resource-reuse-core.json
.venv/bin/python surface/tests/collections/opaque/accounting/count.py \
  --output /tmp/vive-resource-reuse-counts.json
```

The next development measurement should track actual API/context retrieval,
generation and repair across resource clients, with all failed attempts charged.
Do not add shorthand merely to hide a policy branch or count a library as free.
Any stronger Core control remains eligible after independent qualification.
