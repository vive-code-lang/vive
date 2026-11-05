# Header costs, without the test instrumentation

**Optimized artifact sizes match Core; compilation and setup still cost more.**
Receiver `d2bd3e59` with tools `497d8008` compares all six internal Surface forms
with the frozen concise, equally guarded Core control. Before measurement,
30,667 Reference and 123,032 native observations pass, including all original
headers, host refusals and independent invalid-domain providers. Normal byte
admission remains closed.

## Artifact sizes

The same Clang 18.1.8 options, pointer ABI, symbol and original-tape observer are
used on both sides. No test counters or packet bridge are linked.

| Artifact | Handwritten Core | All six Surface forms |
| --- | ---: | ---: |
| O2 object text | 959 bytes | 959 bytes |
| O2 complete object | 1,848 bytes | 1,848 bytes |
| O2 complete shared library | 14,672 bytes | 14,672 bytes |
| O2 complete test executable | 15,960 bytes | 15,960 bytes |
| Stripped executable, all three modes | 14,512 bytes | 14,512 bytes |
| O0 object text | 2,327 bytes | 2,479–2,559 bytes |
| Oz object text | 699 bytes | 698 bytes |

The one-byte Oz text difference does not reduce the complete shared library or
executable. Unoptimized Surface object text is larger. These are **header
artifacts**, not the earlier numeric kernel, a complete FFmpeg deployment, a
compiler distribution or database parity. Equal byte counts do not establish
identical machine instructions.

## Authoring and setup

Both tokenizers (`tiktoken` 0.12.0, `cl100k_base` / `o200k_base`) count the
complete authored files. The source ratio is sensitive to an incidental import
path, so the post hoc diagnostic replaces only Core's path with `header.vive`.
That normalized text is an accounting diagnostic, not another compiled program.

| Count | Surface | Core |
| --- | ---: | ---: |
| Canonical client | 79 | 160 / 162 |
| Client with normalized Core import path | 79 | 150 |
| Canonical client plus common parser | 811 / 814 | 892 / 897 |
| Warm iteration-0 invocation templates | 336 | 169 / 168 |

Canonical client ratios are 0.494/0.488; path normalization raises both to
0.527, missing the minimum 0.50 even in this tiny example. Charging the common
parser once leaves about **9% fewer source tokens**, or about 8% after path
normalization. Invocation templates are JSON argument arrays only; they exclude
teaching, tool envelopes, returned artifacts, repairs and model turns. Neither
those counts nor the favorable raw client ratio satisfy the multi-family source
or whole-agent minimum 2x gate. The parser implementation is shared, not hidden
in a Surface prelude.

## Compilation and execution

Three repeated warm complete pipelines include process startup, query/emission
where needed, Core admission, C export, Clang object compilation and shared
linking, using prebuilt Core tools and the internal Source emitter. Normal byte
CLI admission remains closed; toolchain builds and the normal CLI's dependency
refresh are outside these timings. The Core median is **147 ms**; Surface medians
are **224–261 ms**.
The extra Python emission process typically takes 74–83 ms in selected forms;
the query is another process. These observations expose a startup cost to
improve. They do not describe a controlled cold-cache build or an in-process
compiler. Each command retains its own CPU time and peak RSS through `wait4`.

All 126 runtime samples preload and independently validate the same tape, then
time 4,381,000 complete pointer calls. Nine rounds rotate/reverse treatment
order. O2 medians are **10.39 ns/call** for Core and **10.32–10.71** for Surface.
Raw ranges overlap substantially: Core 9.13–12.38, Surface 8.37–12.96. Oz medians
are 15.37 and 14.46–15.11, also with overlapping ranges. CPU affinity contains
six CPUs; frequency, scheduling and cache state were not isolated. This is
finite observational evidence, **no established runtime speed advantage**.

## Continue improving

First investigate repeated Python startup and query/setup duplication while
preserving provider invalidation, checked admission, all scalar guards and
publication boundaries. Measure the full command again after an actual change;
an in-process microbenchmark alone would not establish a faster user workflow.
Also compare the raw-value/FFmpeg bridges without instrumentation before a
production-boundary cost claim. Keep the frozen controls and losses. Normal
tool/editor rejection coverage and paired admission review remain separate gates.

[Full receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/header-costs.json) ·
[Post hoc source accounting](../../../../../../docs/research/results/borrowed-byte-calls/header-source-counts.json) ·
[Frozen plan](PLAN.md)

```sh
.venv/bin/python surface/tests/libraries/borrowed-bytes/av1/costs/check.py \
  --lake .local/spec-tools/lean-4.19.0-linux/bin/lake \
  --core-tools-built-from 497d8008 --artifacts .local/header-cost-replay
.venv/bin/python surface/tests/libraries/borrowed-bytes/av1/costs/source_counts.py --check
```

Use tools built from the declared Core source. The runner refuses relevant dirty
inputs and retains failed/timeout commands without promoting them to passes.
Generated C, objects, libraries, executables and logs remain ignored.
