# Provider-bound edit costs

To edit a client, use the [provider-bound editing guide](../../EDITING.md).
To time inspection and editing on your checkout, run the
[provider edit benchmark](../../../benchmarks/studies/surface/README.md).
The historical study here also times admission, C emission and object compilation.

The first complete run took a median **2.42 s**
for a pure Ticket helper and **2.39 s** for an independently qualified file
helper. Four provider captures account for **1.78 s / 1.76 s**. These costs
identify a validation bottleneck before any optimization is selected.

The [frozen protocol](PROTOCOL.md) precedes the receiver at `e3607870`. Core tools
were rebuilt at `9a912b54`. The
[raw record](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/provider-bound-edits/costs.json)
retains two preflights and all 22 measured samples, commands, actual serialized
requests/replies and disclosed source contexts. Eleven seeded rounds use warm
dependencies, fresh processes and one allowed CPU on this host. Core/maps/C and
object bytes match exactly across rounds. This is an absolute diagnostic; no
competing-language or whole-agent efficiency ratio is established.

| Median stage | Ticket | File |
| --- | ---: | ---: |
| Inspect and apply, including four provider queries | 1,894 ms | 1,874 ms |
| Normal shared export, including its provider query | 460 ms | 456 ms |
| Core admission | 5 ms | 5 ms |
| Native C emission | 6 ms | 6 ms |
| Clang O2 object | 37 ms | 42 ms |
| Complete elapsed time | 2,422 ms | 2,390 ms |

Stage medians do not sum to the median total. Reported maximum stage RSS is
453,220 / 453,304 KiB; it is not simultaneous whole-tree memory. Phase
instrumentation and record serialization remain inside process/total timing.
Cold builds, linking, runtime execution and model reasoning are excluded. The
existing REST collaboration collector stayed active; unrelated local builds and
tests did not run during timing.

| Token accounting | Ticket cl100k / o200k | File cl100k / o200k |
| --- | ---: | ---: |
| Actual compact JSON requests and replies | 394 / 398 | 524 / 528 |
| Full Surface and loaded provider sources | 357 / 357 | 402 / 398 |
| Foreign test observer, separately disclosed | 0 / 0 | 509 / 511 |
| Total disclosed | 751 / 755 | 1,435 / 1,437 |

Counts use `tiktoken 0.12.0`. Each request/reply and each source file is counted
separately with its exact spelling. No chat wrappers, tool schema or teaching
tokens are guessed. The request records describe internal API calls. Source
context is disclosed, without assuming it is free or always sent to an agent.
The file observer is a trusted test adapter, not hidden language functionality.
This does not complete the minimum whole-agent gate or admit a public editor.

The next bounded candidate is a cheaper final closure recheck using **Core's
own loader**. Exact source bytes and canonical path order must still match the
previously checked snapshot, including transitive symlink targets. Changed
source cannot inherit old declaration facts. Keep the original full-check route
as a control, retain every stale-write/inspection/crash refusal, and measure
complete costs again before selection. Avoid another large compiled query
binary without accounting for its first-build and disk costs; the earlier
[query study](../declaration-query/README.md) remains applicable.

To repeat the first study, run from the repository root at `e3607870`
on Linux with `clang-18` on `PATH`. Build `vive` and `nativeC` in `core/`
with its pinned Lean toolchain, set `LAKE` to that Lake executable’s absolute
path and install `surface/authoring/requirements.txt` in a Python environment.

```sh
run=$(mktemp -d)
python3 surface/authoring/provider-edits/run.py \
  --lake "$LAKE" --core-tools-built-from "$(git rev-parse HEAD)" \
  --artifacts "$run/artifacts"
```

The runner requires clean relevant source and a fresh artifact directory.
`--preflight-only` checks the pipeline without claiming a timed qualification.
Runtime behavior is covered by the separate
[pure-owner](../../tests/editing/provider-snapshot/README.md) and
[physical-file](../../tests/editing/physical-files/README.md) histories.

## Qualified source-only recheck: modest benefit

The [candidate protocol](RECHECK.md) is now fully replayed at `f6d33b76` with
matching Core tools. The
[matched record](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/provider-bound-edits/rechecks/recheck-matched.json)
retains all four preflights and 44 samples. Every emitted Core/map/C/object is
byte-identical between modes and rounds; actual replies and disclosed contexts
are identical too. The explicit mode keyword is charged in both requests.

| Complete warm median | Checked final recheck | Source-only final recheck |
| --- | ---: | ---: |
| Ticket | 2,297.3 ms | 2,249.6 ms |
| File | 2,297.2 ms | 2,250.0 ms |
| Ticket child CPU | 1.818 s | 1.743 s |
| File child CPU | 1.832 s | 1.769 s |

The total-time reduction is about **2%**, with no token saving. Paired
source/checked elapsed ratios span 0.955–1.077 for Ticket and 0.951–1.025 for File;
some candidate samples are slower. These ranges are individual observations,
not confidence intervals. Keep the full checked default. The source-only route
remains a qualified internal control, with a modest result on these small
providers. It does not establish a broad performance win.

Both modes separately pass nine real-provider transaction controls, six exact
peer stale/inspection cases, 48 Reference/144 native pure-owner observations,
and 72 Reference/216 native physical-file observations. Each physical mode
checks 144 real opens/closes. Eight additional source-only loader controls
preserve exact CRLF, invalid-source separation, missing imports, post-read
mutation and equal-byte symlink retarget refusals. The
[retained records](../../../docs/research/results/provider-bound-edits/rechecks/)
keep their pins; these new runs do not relabel the older baseline.

The fresh Core rebuild first exposed a missing octet projection case. Mogball's
exact two-file repair was applied with attribution at `f6d33b76`; the declaration
suite and both real query engines now preserve `u8`/`slice<u8>`. Surface word
binding still rejects those types. The actual pre-repair tool failure preserved
previous Core/map artifacts. An initial multi-target rebuild also reported a
duplicate Projection write failure; a targeted locked declaration rebuild and
subsequent native-tool build passed. No stale metadata fallback was used.

The next candidate should address query process/setup cost while preserving
fresh source checks. Core was asked about snapshot/source envelopes on its
**existing optional declaration executable**, rather than another compiled
binary or a Python import resolver. This remains a coordinated proposal. Keep
the earlier first-build/disk tradeoffs visible, and compare on one matching
source/tool base before selecting it. The optional Opus consultation timed out
without a result and supplies no review evidence.

The [next compiled snapshot experiment](COMPILED.md#qualified-warm-result) is
now qualified: about 2.40× lower warm workflow time with matched artifacts and
explicit first-build/disk limits. It extends the existing compiled query option;
the interpreted and full checked defaults remain.
