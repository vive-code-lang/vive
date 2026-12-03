# Rebuilding a public FFmpeg caller after a Surface edit

A change to the private Vorbis header reader rebuilt two of the 50 checked
objects and relinked the FFmpeg programs. A change to the public identification
signature rebuilt one checked object and its one C caller. Moving the declaration
into a generated header also made a missing argument a C compilation error at
the call site. The measurements below cover developer wall time through a
public test. [Consumer workflow](https://github.com/vive-code-lang/vive/blob/cc68da9b3231b3a8cc02820c58320a6343efb403/ports/ffmpeg/upstream/media.md#iterate-on-a-configured-provider)

## Same check before and after

Each cell gives median seconds across five paired runs, with one warm-up per
arm and alternating arm order. The command runs the Vorbis decode, encode and
chained-copy FATE tests against the configured FFmpeg 8.1.1 programs. The
private edit replaces a four-byte signature comparison in `parser.vive` with
two equivalent two-byte comparisons and alternates back. Every command
returned 0. The count records replaced worker objects in the archive build
directory.

| Edit | M5 Max before | M5 Max after | Xeon before | Xeon after | Worker objects before → after |
|---|---:|---:|---:|---:|---:|
| Repeat without editing | 3.20 | 1.53 | 2.30 | 1.22 | 50 → 0 |
| Private header comparison | 3.03 | 2.25 | 2.30 | 1.83 | 50 → 2 |

Both arms used the same `nativeC` built at `23024a415`, the same Surface
parser and the same host compiler. The two provider builds used separate
configured FFmpeg directories. The baseline rebuilt the archive and forced
both program links. The updated command uses the checked interface for source
dependencies and FFmpeg's Makefile for the caller and program dependencies.
The migration removed six component build scripts and 352 net lines from the
Vorbis provider. [Baseline](https://github.com/vive-code-lang/vive/tree/23024a415/ports/ffmpeg/vorbis) · [Updated provider](https://github.com/vive-code-lang/vive/commit/9ad8aa7b1)

To reproduce, configure each arm with its own `$BUILD` and `$LINK` following
the Vorbis guide. Use the same compiler directory `$CORE` and FATE sample
tree. In a combined build set `$PROVIDER` to `$LINK/providers/vorbis`. For a
single provider set it to `$LINK`. Time the whole command from each checkout.
[Build setup](https://github.com/vive-code-lang/vive/blob/cc68da9b3231b3a8cc02820c58320a6343efb403/ports/ffmpeg/vorbis/README.md)

```sh
PYTHONPATH=ports/ffmpeg python3 -m vorbis.build "$PROVIDER" --core "$CORE" --smoke "$BUILD" --samples "$SAMPLES"
```

## From a source edit to a stock comparison

The focused command builds the selected provider, makes the public caller,
inspects its linkage and runs an independent stock comparison. These are
seconds from command launch to exit with a warm build. The machines were an
Apple M5 Max with Apple Clang 21 and a Xeon Platinum 8573C with Clang 18.1.3.
Other development jobs shared the machines. In particular, the M5 ran
concurrent compiler builds during the focused measurements. Use the paired
test above for the before/after comparison. [Command and providers](https://github.com/vive-code-lang/vive/tree/cc68da9b3/ports/ffmpeg/upstream) · [Compiler](https://github.com/vive-code-lang/vive/tree/23024a415/core)

| Consumer | Trials | M5 repeat | M5 body | M5 signature | Xeon repeat | Xeon body | Xeon signature |
|---|---:|---:|---:|---:|---:|---:|---:|
| Vorbis parser, decoder and encoder | 5 | 3.03 | 7.95 | 4.54 | 1.29 | 2.28 | 3.03 |
| URL registry, archive | 3 | 1.39 | 1.61 | 2.01 | 0.36 | 0.57 | 0.67 |
| URL registry, co-compiled | 3 | 1.60 | 2.08 | 1.75 | 0.74 | 1.09 | 1.10 |

For Vorbis, the body edit changed `vp_ident.o` and `vp_modes.o`. The signature
edit made the minimum header length an argument to `vp_ident` and passed 30
from `parser_host.h`. It changed `vp_ident.o` and `libavcodec/vorbis_parser.o`.
On Xeon the median provider-build stages were 62 ms for a repeat, 280 ms for
the body and 209 ms for the signature. The rest includes make, inspection,
the public probes and Python startup. Both hosts matched all 49 captured
products and passed 26 FATE targets. A deliberate parser change yielded
`modes[1].pad[0].packet_byte[1].flags`, expected 9, observed 8 (exit 1).
Replaying the saved input after restoring the worker returned 0. A stale
adapter failed at compile time (exit 2). Both the wrong library search path
and a stale configured source link failed (exit 1). Each corrected build
passed (exit 0).

```sh
./dev consumer ffmpeg vorbis --core "$CORE" --build "$BUILD" --stock "$STOCK" --samples "$SAMPLES" --report /tmp/vorbis.json
./dev consumer ffmpeg vorbis --core "$CORE" --build "$BUILD" --stock "$STOCK" --case "$CASE"
```

For URL lookup, the body edit reversed the byte loop in `url_registry_equal`.
The signature edit added a word argument and passed zero from
`registry_abi.h`. In archive mode only the signature edit recompiled
`libavformat/protocols.o`. In co-compiled mode either edit recompiled that
object. All other FFmpeg objects kept their timestamps. The stock probe
compared 84 observations. The mixed delivery test accounted for 22 embedded
roots and three external URI roots, then changed only the embedded predicate
and observed the new lookup result. Restoring the predicate restored the
original result. [Mixed delivery fixture](https://github.com/vive-code-lang/vive/blob/cc68da9b3231b3a8cc02820c58320a6343efb403/ports/ffmpeg/upstream/tests/provider_delivery/check.py)

```sh
python3 ports/ffmpeg/upstream/tests/provider_delivery/check.py --source "$FFMPEG_SRC" --core "$CORE" --out "$WORK"
./dev consumer ffmpeg url-registry --core "$CORE" --build "$WORK/external" --stock "$STOCK" --report /tmp/external.json
./dev consumer ffmpeg url-registry --core "$CORE" --build "$WORK/co-compiled" --stock "$STOCK" --report /tmp/local.json
```

For a test independent of FFmpeg, run `make test-core-build-inputs`. Its
linked C caller exercises a transitive import through a symlink, a result
layout change, an embedded worker, archive member removal and a retry after
an archiver failure. A traced repeat invoked zero compilers or archivers.
The result layout edit invoked `nativeC` once, compiled the worker and its
caller, and assembled the new archive. [Linked caller](../../../core/tests/integration/native_artifacts_check.py)
