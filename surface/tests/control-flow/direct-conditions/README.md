# Direct statement conditions

Ordinary scalar comparisons used directly by `if` or `while` now lower to the
existing Core conditional. This removes an intermediate Bool0/1 join and retest.
Left/right operands still execute once in source order through their normal
checks. Arithmetic/domain/byte guards, propagation, cleanup and partial effects
remain intact. Other conditions and ordinary Boolean values keep their existing
value path; no source syntax, public API or Core ABI changes.

The [contract](CONTRACT.md), [35 manual histories](CASES.json) and
[Source](source.vive) were frozen at `30936c3df` before lowering changed. They
cover six comparison polarities, zero/max loops, real narrow-index and bounds
failures after writes, operand traps/order and ordinary Result Err0 propagation.
The ten APIs remain exact. Twenty prechange products were captured separately;
new Core text totals 15,784 bytes / 1,053 lines versus 18,078 bytes / 1,273 lines.
These are generated-text measurements, not native binary size or execution time.

The first actual runtime exits 0 with an inspected passing report: 163 commands,
70 Reference / 140 native observations (both call routes, GCC O0/O3). Normal
check/API/body inspection and twenty CLI emissions pass. Every product receives
real Core admission and independently typed C consumers checking all words,
final bytes, canaries and unpublished trap sentinels. Forty executables retired:
625,936 logical / 655,360 allocated bytes. No Rust outputs were produced.

Fifteen focused methods pass in normal/optimized Python; 81 units pass normally.
The initial new shape test incorrectly expected two jumps, missing an existing
empty-else join; twelve subcase assertions failed. Correcting that structural
bound changes no compiler, Source or numerical answer. Original receipts remain
separate. The first actual runtime passes. Its producing base is `30936c3df`
plus captured compiler/test files, not a clean-commit run.

```sh
python3 surface/tests/control-flow/direct-conditions/runtime.py /tmp/vive-conditions \
  --head "$(git rev-parse HEAD)"
```

Use an unused output path and stable HEAD/compiler/tools during execution.
[Retained Linux evidence](EVIDENCE.md) preserves exact inputs and complete
observations. This
addresses one #386 trip-recognition obstruction. Affine stream discovery,
proved successful-lap guards, bulk-copy selection and actual application/compiler
performance remain separate work; no speed or whole-agent token win follows.

[Independent real-client measurements](../../../../benchmarks/results/2026-11-13-surface-backpointer/DIRECT-CONDITIONS.md)
confirm trip recovery and record the remaining slowdown, including an approximate
17% regression at 64/4096. Preserve these negatives; no speed win is claimed.
