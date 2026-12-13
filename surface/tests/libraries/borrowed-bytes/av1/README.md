# Original AV1 header control

The [typed header reader](../../../../../benchmarks/cases/surface/surface_av1_header/header.vive)
borrows the supplied bytes and returns a `Header`. Try a two-byte header
that declares four payload bytes.

```sh
./vive run benchmarks/cases/surface/surface_av1_header/header.vive header hex:0204
./benchmarks/bench check surface-av1-header
```

The first command returns `Ok(6,4,0)`. The declared span includes payload
bytes that need not be present. The [native case](../../../../../benchmarks/cases/surface/surface_av1_header/workload.cpp)
checks all 4,381 tape rows against the Vive, C++ and Rust readers.
`observe` returns the tag and three words. An invalid header returns four
zeros. See the [draft cost comparison](costs/README.md) for the earlier compiler.

## Borrowed windows and grouped exports

The [typed client](typed.vive) checks the word payloads from the reader.
A selected header must satisfy all three domain checks even when the
caller keeps only the span. A malformed header returns a stored `Err`.
An invalid window refuses before the reader runs.

Run the [call tests](../../../component/test_byte_library_calls.py),
[grouped exports](../../../component/test_byte_export_batch.py) and
[six deliberate mistakes](../../../component/test_byte_mutations.py)
against the original observations.

```sh
python3 -m unittest surface.tests.component.test_byte_library_calls \
  surface.tests.component.test_byte_export_batch surface.tests.component.test_byte_mutations
```

## Historical provider and tape

`headers.bin` and `headers.c` are byte-for-byte originals supplied by the Core
team before a Surface borrowed-byte implementation. The checked endpoint is
`av1_sized_obu_header` in [header.vive](https://github.com/vive-code-lang/vive/blob/ce08afb7ca1dcea49ce653ba40a387147d4e4110/ports/ffmpeg/av1_obu/header.vive),
published at `ce08afb7ca1dcea49ce653ba40a387147d4e4110`.
The replay checks the [local Core worker](header.vive) against the original tape.
Keep expectations independent of the Surface implementation.

The 98,313-byte tape contains 4,381 observations over 1,886 distinct input
bodies: 1,574 accepted headers and 2,807 refusals. In 1,142 successes the declared
span exceeds the supplied bytes. The original C receiver checks all three
success words; refusal publishes no success payload. It prints `4381 1574 2807`.

Format: a little-endian 32-bit row count, then five little-endian 32-bit words
per row (`length,success,span,payload,kind`) followed by exactly `length` input
bytes. A refusal's three inactive words are not an expected success payload.
Do not rewrite this tape from the compiler or normalize its accepted encodings.

The project-authored C receiver retains the root [LICENSE](../../../../../LICENSE)
and [NOTICE](../../../../../NOTICE). Imported checked AV1 source and FFmpeg patch
context retain their own recorded terms. The separately supplied packet media
and original result tables remain in ignored research storage until the packet
receiver and their redistribution provenance are reviewed; they are not a new
Surface result.

The [byte-call plan](../PLAN.md) distinguishes Core baseline, internal Surface
integration and actual packet-loop gates. Merely inspecting this tape establishes
no executed comparison, architecture coverage, speedup or native proof.

Local Core baseline receiver `136e1001` with tools `4fd3233b` passes 4,417
Reference / 13,287 native observations. These include all original decisions,
24 additional literal headers and 12 half-open window cases; 72 window calls run
against read-only memory between guard pages across O0/O2/fatal ASan/UBSan.
Reference also checks unchanged external bytes and zero checked allocations.
[Complete process receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/core-baseline.json)
retain source/tool pins and all 92 commands. This remains a Core baseline,
not a Surface byte connector or actual packet-loop replay.
