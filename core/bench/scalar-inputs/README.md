# Scalar inputs at a call

A call may pass an integer literal to a read-only word parameter. It may pass the same live scalar to several read-only parameters, including `T:integer` or `T:float` parameters. The compiler establishes that the callee keeps each such slot on every checked instruction and both return edges. Its existing slot signature still governs outputs and ownership. No programmer annotation is needed.

A helper can lend a read-only word to another procedure. The private worker receives the word by address when it or a callee takes a shared reference to that slot. A literal or repeated argument can supply temporary storage. [Forwarded address](../../tests/unit/LoopInputs.lean) · [Logical calls](../../tests/integration/source_forms/logical_calls/arguments.py)

A helper may read a word through a shared reference, project a shared record field, or compare two borrowed structural keys while preserving an unrelated scalar parameter. The comparison lowers to an initialization and, for distinct references, a call that receives only the two operands and the result. Writes to the scalar on either return still require its own caller slot. [Borrowed comparison](borrowed.vive)

Packing or unpacking a record changes the record slot and its named fields. A literal can flow through a helper that moves a separate record. Unpacking a field into the literal's parameter still requires a writable argument. The `record_words` example covers both return edges. [Scalar examples](inputs.vive)

`buffer.init` and `slots.init` read their capacity word. A successful allocation initializes the destination. A refused allocation leaves the destination vacant. A helper can therefore receive a literal capacity when its checked calls preserve that word. A helper that writes back to the capacity still needs a writable caller slot. The `storage_literal` example exercises success and refusal at each allocation. [Scalar examples](inputs.vive)

To check these calls, run `python3 bench/scalar-inputs/check.py` from `core/` with the [Core tools](../README.md) built and a C compiler installed. The runner compares reference results and checks that the C caller gets the original scalar bits on both exits. For a provider that reads a host field, follow the [host projection fixture](host-reads/README.md).

VC-007 admits preserved word literals. VC-013 continues to govern entry types and foreign grants at the selected host boundary. VC-016 preserves the storage operations, their allocation effects and both return paths. [Core rules](../../spec/SPEC.md#vc-007) · [Surface rules](../../../surface/spec/SPEC.md#vc-007)

When a Vive helper forwards the value, the checker follows each receiving parameter, including through recursion. Each parameter is visited at most once during discovery. The `repeated` example passes one word twice through `forwarded_quotient`; the division may still refuse a zero divisor. A write on either return path requires a named caller slot. [Forwarding proof](../../Vive/Core/ScalarForwarding.lean)

```vive
call pcm_packet_size align depth rate channels 0 batch ?
call aiff_packet_finish request request align unit whole duration ?
```

Ordinary scalar parameters can write back to their callers. A write on a refusal branch is enough to reject the shorthand. At a direct trusted C leaf, a live word passed by value accepts a literal or repeated input if both return signatures keep it live. A word consumed on either return needs a separate caller slot. Checked Vive helpers can forward the same input through ordinary calls to a trusted C leaf. Every ordinary receiver must preserve the slot, and each occurrence at the C leaf must be a by-value word retained on both exits. Integer literals use the ordinary word parser, including hexadecimal and range errors. An equal floating-point input copies its existing representation without doing arithmetic. [Examples](inputs.vive) · [Operand certification](../../Vive/Core/ScalarInputs.lean)

The elaborator creates one private initialized word per distinct literal at procedure entry. The native emitter gives each repeated scalar its own C object when calling an internal `restrict` parameter. Lean proves that a certified argument keeps its complete slot value on every reachable reference-machine visit. Two such inputs that start equal still agree on return. Writing those two identical results back has exactly the effect of writing once. The C compiler and the foreign provider remain trusted boundaries. [Machine proofs](../../Vive/Core/WordInputs.lean) · [Generated call](../../Vive/Core/Native.lean)

For a C provider, the separate word-ABI model projects either ordinary return onto the caller. The provider chooses its status and output words. Only originally vacant formals selected by that return can receive a staged word. Every occurrence of a protected input restores the original caller slot. The provider can still change external state. Its module grant, ABI and nounwind obligations apply. [Boundary proof](../../Vive/Core/ForeignWords.lean) · [Native example](foreign.vive)

## Actual FFmpeg code

The application and timing results below were collected on the original implementation and its parent. The focused [reference and native replay](check.py) also runs with the compiler built from this checkout.

The [port patch](ffmpeg.patch) applies to `5d523711ceceac61f9732f57bf255a801e1946a9`. Its three call sites are the AIFF container packet scheduler, the standalone probe's AIFF packet reader, and the probe's WAVE stream reader. Counting each complete procedure, the three edits save eight tokens apiece with both o200k_base and cl100k_base. [Counts](results/author.json)

| Product or policy | Explicit temporaries | Shorthand |
| --- | ---: | ---: |
| GCC 13.3 AIFF packet entry, O3 machine text | 219 bytes | 219 bytes |
| GCC 13.3 zero-bitrate PCM size entry, O3 | 216 bytes | 216 bytes |
| Clang 18.1.3 AIFF packet entry, O3 | 264 bytes | 264 bytes |
| Clang 18.1.3 zero-bitrate PCM size entry, O3 | 218 bytes | 218 bytes |
| Standalone GCC O2 Vive ffprobe, file / machine text | 159,944 / 117,267 bytes | 159,944 / 117,267 bytes |
| Standalone GCC O2 AIFF tool, file / machine text | 39,744 / 13,590 bytes | 39,744 / 13,590 bytes |

Machine text matched byte-for-byte for every row. The runnable probe and AIFF tool were built twice, first with the prior compiler and explicit temporaries, then with the candidate and patch. The port's existing stock FFprobe 8.1.1 checker passed 396 JSON field comparisons across 22 general cases plus 382 AIFF comparisons across 27 cases, including file and pipe input. Both full reports are identical. These executions establish behavior and size. They did not measure media throughput. [Port results](results/probe.json)

GCC ASan/UBSan and Clang O3 LTO also compared both source forms directly. Per compiler, 8,800 AIFF inputs gave 967 successes and 7,833 refusals. The AIFF reference in the C driver independently computes whole-packet length, start sample and duration. On 12,000 PCM inputs the two arms matched all 10,200 successes and 1,800 refusals. Every refusal left the output sentinels intact. A separate Core interpreter comparison matched 108 AIFF projections and 60 PCM calls. The general example adds a backedge to the first authored label, a repeated f32 operation, and a sibling scalar pair alongside a checked byte window. [Checker fixture](check.py)

## Public-source replay

The public probe at `cc1ef91f70808446c7725f2015cb5a3cb8906d27` uses named temporaries for four constants in three procedures. We compiled the original and [literal forms](public-ffmpeg.patch) with compiler `1f3e8d675687b708dd192e758db9bee26cc2ef90` and GCC 13.3 at `-O2`. The whole `vive-ffprobe` executable was 159,888 bytes in both builds. Its 116,147 bytes of `.text` matched byte for byte. Both executables independently matched stock FFprobe 8.1.1 on 396 general comparisons across 22 cases and 382 AIFF comparisons across 27 cases. The two JSON reports match the [retained observations](results/probe.json).

| Complete procedure | o200k_base, named → literal | cl100k_base, named → literal |
| --- | ---: | ---: |
| `probe_mkv_clock` | 354 → 346 | 352 → 344 |
| `probe_video_rate` | 127 → 111 | 131 → 115 |
| `probe_rescale` | 83 → 75 | 81 → 73 |

The earlier `5d523711` probe also imports an unpublished version of the standard bit reader that uses typed `clz`. Replaying that complete snapshot on the public compiler stops at `bit_reader.vive:127`. The original AIFF writer from that snapshot builds in both forms. Each has 39,744 file bytes and the same 13,590 bytes of machine text. These are separate products from the public probe above.

The combined compiler at `124c514eae967de0abda265dd220485feb3f656d` produced identical C for all 44 probe exports and all 11 historical writer exports in each arm. Its 351-target build audited 5,588 public theorem declarations. The dedicated native caller passed all 126 calls with GCC sanitizers and Clang LTO, alongside seven reference outcomes, six admitted controls and twelve refused aliases or literals. The borrowed-window native and reference suites also passed. The product replay measured behavior and size. [Versions, sizes and token counts](results/public-main.json)

## Compiler cost

Four existing export requests produced identical C under both compilers. Each ran in a fresh compiler process. We ran two warm and 16 measured paired blocks, rotated case position and alternated arm order on a shared host without CPU pinning. A first implementation rebuilt every procedure body to search for literals. Its f32x8 compile ratio was 1.043 with interquartile interval 1.032–1.055. The final implementation skips that reconstruction on ordinary source and calculates call-slot indices only for relevant cases.

| Existing request | Candidate / parent median wall | Interquartile interval |
| --- | ---: | ---: |
| Local PCM size policy | 0.954 | 0.946–0.967 |
| Complete AIFF module, packet export | 0.965 | 0.953–0.983 |
| Complete WAVE probe module, stream export | 0.974 | 0.967–0.991 |
| Eight-f32 resampler, accumulator export | 0.989 | 0.980–1.001 |

The four cases share a host and are a small compiler-cost screen. Each CSV contains both warmups and all 128 measured child runs, including elapsed and child CPU time. The two cohorts used separate binaries. [Initial rows](results/initial-compile.csv) · [Selected rows](results/compile.csv)

## Replay

The private word-binding trial in `value-bindings.vive` exercises a cursor that writes back while
its neighbor works on a private copy, including on refusal. From `core/`, run
`lake env lean --run bench/scalar-inputs/ValueBindings.lean bench/scalar-inputs/value-bindings.vive`
to check source names and concrete types after specialization.

The [scalar runner](check.py) runs the reference examples and links a [C caller](native.c) that exercises signaling and quiet NaNs, repeated words and literals passed to a stateful provider on both outcomes. It also checks writes on each ordinary exit and consuming foreign declarations. `CC` and `CFLAGS` select the C compiler and flags, for example `CC=gcc CFLAGS='-O2 -Werror=restrict -fsanitize=address,undefined -fno-sanitize-recover=all'`.

To reproduce the port edits, apply `ffmpeg.patch` to an isolated checkout of the pinned port, build the probe and AIFF writer with `ports/ffmpeg/{probe,aiff}/build.py --native-c <candidate>`, then run `ports/ffmpeg/probe/check.py --app <probe> --stock <stock-bin-dir> --work <scratch> --aiff --aiff-writer <writer>`.

For the public replay, check out `cc1ef91f70808446c7725f2015cb5a3cb8906d27` with `core/std`, `core/runtime` and `ports/ffmpeg`. Build with `ports/ffmpeg/probe/build.py --out <probe-dir> --native-c <candidate>` and `ports/ffmpeg/aiff/build.py --out <writer-dir> --native-c <candidate>`. Apply `public-ffmpeg.patch` in a second checkout, run both probes with the same stock executables and writer, and compare the JSON reports and extracted `.text` sections.
