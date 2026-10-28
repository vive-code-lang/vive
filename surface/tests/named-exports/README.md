# Named callable composition

The development `emit-core-export` command accepts `--export-name NAME` to
choose the public Core entry. Existing calls still emit `surface_export` with
their original source maps and ABI. Naming an export does not rename the Surface
function or change its API fingerprint. Named shared emission makes generated
helpers private and avoids collisions with the chosen public name.

```sh
./surface/vive emit-core-export surface/tests/named-exports/left.vive \
  --entry left --export-name left_entry --calls shared --output /tmp/left.vive
```

The [contract](PROTOCOL.md), eight helper cases and 234 literal combinations of
the two actual application modules were frozen at `02b0ca13`, before
implementation `8dc7a6b0`. Ordinary Core imports now compose both independently
generated modules. Named shared helpers resolve within their own source file;
a public name such as `surface_fn_1` selects a different private helper name.

The [retained evidence](../../../docs/spec/results/surface-named-exports.json)
records full execution at `9204fcdb`, using Core tools built at `fff80469`.
Each of Clang and GCC passes **976 Reference / 2,928 native observations**:
all four inline/shared combinations, the original application modules, and
the helper-prefix case. Four privacy/duplicate admission refusals and four
admitted wrong-result controls remain distinct. All nine sanitizer execution
logs per compiler are empty. Native traps leave both output sentinels untouched,
including when the first call succeeds and the second fails.

After integrating Core checker traversal, lookup and diagnostic changes, both
complete suites repeat at `06d9611c` with tools built from that same revision.
All observations and wrong-result controls agree with the original run; the
retained report preserves both cohorts and their separate source/tool pins.

At `d3291898`, a separate executable comparison against the preimplementation
compiler preserves all eight default source/map pairs byte for byte and all
four public APIs. Both call strategies reject a collision obtained from the
actual checked Core provider query without overwriting existing source or map
files. Five naming unit groups also cover invalid identifiers and unsupported
commands; the full 302-group implementation suite passed before evidence tests.
These are finite fixtures, not a compiler proof or a token/performance result.

```sh
python3 surface/tests/named-exports/replay.py \
  --lake /path/to/pinned/lake --cc clang \
  --core-tools-built-from YOUR_TOOL_BUILD_REVISION \
  --artifacts /tmp/vive-named-clang --report /tmp/vive-named-clang.json
python3 surface/tests/named-exports/evidence.py \
  --check docs/spec/results/surface-named-exports.json
```

Repeat the replay with GCC and a fresh artifact directory. Both tracked sources
and HEAD must remain stable and clean throughout execution. Generated Core/C,
binaries and full logs stay outside Git; the retained JSON preserves original
pins, observations and command receipts with normalized local paths.

Core D44/C43 is integrated from public `c0364581`. The paired D45/C44
addition is committed at `7393a1a2`, preserving its reviewed source and inventory.
All 92 Core conformance fixtures pass locally at that D45 revision. Both full
Surface suites repeat at `a25425fb` with Core tools built from that same source:
976 Reference / 2,928 native named-module observations and 104 / 312 collection
observations per compiler. The named report retains this third `expanded_core`
cohort alongside the original and reconciled runs. All observations and controls
agree; the original pins remain unchanged.
Default ABI and source APIs remain unchanged.

Jeff's Technical Director independently replayed the exact public candidate
`4cbe835b`, using Core and baseline Surface source at `7bbbf84e`. The
[peer-produced report](../../../docs/spec/results/surface-named-exports-peer.json)
records 450 Reference results and 900 GCC/Clang calls per mode, 290 refused
inputs per mode with output sentinels preserved, four default source/map pairs,
an 11-input helper check and 44 public-helper-prefix calls. Its raw helper rows
are retained unchanged. The oracle code and full application observations are
not bundled in that report; these are attributed peer results, not another local
execution. Our full local receipts and exact pins remain separate above.

A [separate peer Rust report](../../../docs/spec/results/surface-named-exports-rust-peer.json)
uses the public `c0364581` Core compiler and named Surface sources at `4cbe835b`.
Jeff's Technical Director reports, per call mode, 450 joined Rust calls,
450 split Rust calls and 900 C ABI calls, including 290 refused inputs with
output sentinels preserved. The small report contains counts, build provenance
and generated-module sizes, not the oracle or full execution streams. It is
retained unchanged and attributed to its issuer; it is not a local Rust run,
a performance comparison or an extension of Surface's host ABI.
