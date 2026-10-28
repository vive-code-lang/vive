# Input guards before physical effects

Both Clang and GCC pass **248 Reference and 744 native observations** at
`82fcc0d8`, with coherent Core tools from `d3b571f7`. The
[contract freeze](PROTOCOL.md) at `247a1067` retains all 42 historical two-owner
cases and adds 20 literal boundary holdouts. Direct and static-forwarded exports
run with both call strategies, at O0/O2/ASan+UBSan. All 496 sanitizer execution
logs are empty. Eight missing/wrong foreign grants refuse per compiler.

The function deliberately ignores its first Result and last named-sum inputs.
Malformed tags, active payloads and nonzero padding still trap before any file
opens. Valid unused inputs preserve the worker's exact output, physical events,
finalization counts and live-owner state. Error zero remains valid input.

A deliberately delayed padding check is admitted by Core and returns the correct
trap with untouched output words. **Reference cannot distinguish its physical
effects.** The independent native observer catches the unwanted open/read/close
sequence on all four entry/strategy paths. This is why equal return values alone
are insufficient evidence for the boundary contract.

[Retained observations](../../../../docs/spec/results/surface-public-outcome-effects.json)
include every literal result and process record. The original driver reused four
model-admission log names before and after mutation: both exit statuses survive,
but only the latter raw log file remains. Native and sanitizer observation logs
are distinct. A subsequent naming fix preserves both admission logs on future
runs; it does not relabel these measurements.

```sh
python3 surface/tests/public-outcomes/effects/replay.py --lake /path/to/pinned/lake \
  --cc clang --core-tools-built-from FULL_BUILD_COMMIT \
  --artifacts /tmp/vive-outcome-effects --report /tmp/vive-outcome-effects.json
```

Use fresh artifacts and unchanged committed source; repeat with GCC. The native
adapter changes only call arity and input parsing around the existing independent
physical observer. The finite Reference provider has its separate limits.

This strengthens S-OUTCOME-006 evidence without changing D36/C35, Core semantics,
resource admission or public custody. It establishes neither arbitrary foreign
fault safety, cancellation handling, token savings nor general native correctness.
