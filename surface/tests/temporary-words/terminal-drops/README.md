# Terminal scalar cleanup: qualified experiment, no O2 size gain

The test-only pass removes unmapped word-local drops immediately before typed
procedure returns. It preserves entry initialization, guards, call-output
vacancy, consumed-input restoration, formal output drops and every resource
instruction. The normal compiler remains unchanged.

At `33c16de9`, the repaired candidate passes 532 Reference/1,596 native
failure-scope observations and 100/300 independent transition/older-owner
observations. These include malformed ignored payloads, exact slot budgets,
cleanup order and untouched output sentinels. Native runs cover O0/O2 and fatal
ASan/UBSan. [Retained receipts](../../../../docs/research/results/terminal-scalar-drops/)
have a separate mode that cannot pass as normal, output-only or lazy qualification.
All 732 Surface unit tests pass at this checkpoint.

## What is preserved

The [actual-Core proof](PROOF.md) relates live-word drops, formal-prefix
agreement and caller restoration, including saved byte parents. It has explicit
slot assumptions; it does not prove the Python text transform or native backend.
The [independent observer control](observers/README.md) passes eight literal
cases at `c8cd2cee` and retains these distinctions:

| Observation after completed execution | Result |
| --- | --- |
| Declared host values and resource observations | Equal |
| Restored caller frame | Equal |
| Complete opaque leaf frame | Different: scratch remains live |
| Minimum interpreter fuel | Different: one less executed drop |

Do not advertise whole-frame, instruction-trace or equal-fuel equivalence.
The [contract](CONTRACT.md) bounds the experiment to generated typed exports.

## Measured artifacts and decision

Matched instrumented O2 fixtures show shorter generated text, with unchanged
optimized text sections and executable sizes:

| Fixture | Core bytes, before → after | C bytes, before → after | O2 text / ELF |
| --- | ---: | ---: | ---: |
| Replace primary error | 8,464 → 7,084 | 26,412 → 24,144 | 4,505 / 21,680 B, unchanged |
| Preserve both errors | 8,299 → 6,919 | 26,012 → 23,744 | 4,537 / 21,680 B, unchanged |

The C output matches the earlier terminal screen byte-for-byte. Its older warm
timing observations retain their original revision; they are not a fresh timing
result for this repair. These are fixture artifacts, not deployed application
sizes. Keep this experiment separate and unselected. Focus subsequent work on complete
authoring/compile cost and useful language coverage instead of treating smaller
intermediate text as the deployment goal.

Core's independent review of public `dc33cc70` reports 176 Reference and 448
native calls, including 64 physical file opens/closes with intact contents and
zero live files. It reports matching formal projections in 24 pairs, all five
proofs/eight observer controls, six preserved source-map pairs and 20 matching
imported-fault observations. Its shared file entry stays 247 text bytes and
16,768 ELF bytes while generated C shrinks. These are peer-reported results,
not additions to the local receipts above; exact sources were requested for a
later replay. The bounded review is complete without a default promotion,
whole-frame or equal-fuel claim.

Run the peer receiver with `--mode terminal`. The failure-scope receiver takes
`--normal --omit-scratch-drops`; both require the pinned Lake, actual tool-build
revision and fresh artifact directories. Run the observer receiver separately
with `--lake`, `--core-tools-built-from` and a fresh `--report` path. Use Core's
Lean 4.19 toolchain for `TerminalWords.lean`; no proof runtime is deployed.
