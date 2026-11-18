# std.vector shrink qualification

The existing S-LIBRARY-023 contract is unchanged. This separate cohort executes
shrink_to/shrink_to_fit and their init/push/pop/release paths. It adds eight new
independent histories; it does not relabel the [original ten split histories](../vector/QUALIFIED.md).

## Source pins

| Material | Revision |
| --- | --- |
| Frozen application, eight manual cases, new observer and origins | `e0201d9fb1bdc251d5eb88619bc934ca78bfc7b1` |
| Production std.vector module, unchanged | `3bf317fa2198c9ce73a0871caaf5322913111abd` |
| Runtime receiver/source | `f4f12db79ca360511e2268e9ae82104c3460850b` |
| Compiler tools, unchanged | `6b77430670fcbb7c0833d8335b5fed51344b7909` |

[CASES.json](CASES.json) freezes literal outputs, raw trap sentinels, allocation
requests and completed resize events. [ORIGINS.json](ORIGINS.json) pins the seven
original dependencies and the separate observer. No compiler, Core, ABI, public
API or production library implementation changes are included.

## Recorded checks

| Gate | Actual exit | Observed scope |
| --- | --- | --- |
| Source/API/emit/Core admission | 0 | 6 commands |
| Runtime receiver | 0 | 22 commands; 16 Reference and 48 native observations; 2 maps; 6 ELF hosts |
| Runtime supervisor | 0 | 17.694 seconds; no timeout/interrupt |
| ASan+UBSan compiler/process checks | 0 | Four actual compiler/run commands across both call modes; empty saved sanitizer diagnostics |
| Output retirement | Included in runtime | 6 hosts absent; 303104 allocated and 286432 logical bytes recovered |

Both inline and shared call modes run O0/O2 and O1 AddressSanitizer with
UndefinedBehaviorSanitizer. Repeated observations across those modes are not new
independent histories. The eight independent cases are:

| History | Literal purpose |
| --- | --- |
| empty-zero-fit | Empty zero-capacity shrink succeeds without an allocation |
| empty-reserved-fit | Empty reserved storage is freed directly, without a resize callback for that free |
| already-fit-noop | Equal live length/capacity leaves allocation history unchanged |
| minimum-floor | Minimum four keeps a four-word allocation for two live elements |
| floor-above-capacity-noop | UINT64_MAX minimum does not grow or reallocate |
| contraction-refused | Denied smaller allocation preserves all original live values |
| growth-then-contraction | Initial growth then successful contraction preserves drained values |
| selected-raw-guard | Trap after contraction publishes no result and releases live backing |

## Observer and scope

The new [observer](observer.c) reports actual raw output words and resize events
with old/new byte sizes, copied byte count and acceptance. Successful positive
resizes copy min(old_bytes,new_bytes) before recording the completed event;
refusal neither copies nor frees the original block. All literal contents/counts,
requests, copy events and zero-live-block expectations agree. The raw-guard row
checks unchanged sentinels and cleanup, not inaccessible internal element contents.
Direct empty free, equal-capacity no-op and above-capacity floor retain distinct
observations.

The original growth-only observer stays byte-identical, SHA256
`37812484fe7c16801434cda4c21a418d681e7b69f7b8b666e044ce50f2f5f526`.
The seven dependency origins remain unchanged. Physical resize events are not
Source length/capacity APIs, backing-address identity or finalizer-order proofs.
Reserve/append are not executed here; prior append evidence keeps its own pins.
Full-word element/exhaustion, generic/owning elements, borrowed views and native
owner entries remain outside this cohort. No new full suite, performance, binary
size, token-efficiency or native theorem claim follows.

## Retained receipts

`.research-cache/evidence/std-vector-shrink-linux-20261118-local` retains actual admission, runtime and supervisor
summaries, compiler/process exits and sanitizer diagnostics. All six owned ELF
hosts are retired. No Cargo output was created; the active Lean cache remains
for ongoing work. Next work is a separate checked collection access/borrow
connector, not a further permission granted by this coverage update.
