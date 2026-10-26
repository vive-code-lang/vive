# Synchronous resource contract controls

This directory starts the independent S1 resource corpus. `pair.vive` is **hand-authored Core**, not Surface source or generated output. It uses Core's existing opaque cursor library without changing its implementation. The Surface `using`, imported resource and `Result` connectors remain unimplemented.

The paired client opens two cursors, reads one byte from each and closes in reverse acquisition order. An unsuccessful second acquisition closes only the first cursor. EOF or either close error still discharges every acquired cursor once. The exported result is published only when the reads and both closes succeed.

The retry client distinguishes two contracts: `cursor_try_destroy` may refuse while retaining custody; `cursor_destroy` consumes on both success and error. Retrying a consumed close must be rejected statically. Reading after a retained refusal is permitted. These are separate outcome policies, not a universal rule for SSH, transactions, workers or other resource families.

`cases.json` fixes literal expected outcomes and adapter event order before the native test harness is implemented. Inputs refer to bytes `[11, 23, 37, 49]`. The controlled host will use actual read-only files and record acquisition, reads and closure. `fail_open` identifies an acquisition attempt; `fail_close` identifies the acquired handle. A simulated close error occurs after consuming that handle. A try-close refusal occurs before any close and preserves the same handle. This is test injection, not evidence of a particular OS error.

The fixture passes Core source admission. `replay.py` exercises all 12 scenarios at `-O0`, `-O2` and with AddressSanitizer/UndefinedBehaviorSanitizer, using the actual files opened by `adapter.c`. Clang and GCC each passed 36 native observations. The runner also rejects three custody violations, missing and incorrect host grants, and reference execution of foreign leaves. An admitted mutation reverses finalization order while preserving the scalar output and leak count; the independent event oracle detects it.

```sh
python3 surface/tests/resources/replay.py --cc clang --artifacts /tmp/surface-resource-clang --report /tmp/surface-resource-clang.json
python3 surface/tests/resources/replay.py --cc gcc --artifacts /tmp/surface-resource-gcc --report /tmp/surface-resource-gcc.json
```

Build Core's pinned `vive` and `nativeC` first and use fresh artifact directories. Missing compilers or sanitizers fail. The initially attempted negative-fixture imports were absolute, which selected the wrong Core path; the runner now emits required relative imports. That harness failure remains separate from the passing runs.

The result still does not establish a Surface resource connector. These clients deliberately expose one coarse failure outcome; a richer Surface API must declare how primary and cleanup errors combine. The accepted try-close path treats an unexpected OS close failure as a harness error, rather than falsely reporting retained custody. The trusted adapter remains responsible for the actual external action and accurate outcomes; these finite checks do not prove a foreign provider, concurrency policy or every resource family.

The [retained observations](../../../docs/spec/results/surface-resources.json) record both compiler runs against the frozen cases. They identify their Git bases and preserve the absence of Surface generation and foreign reference execution.
