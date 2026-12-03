# FFmpeg AVUtil measurements

To inspect a recorded FFmpeg utility operation, read the saved samples from the repository root with Python 3.11+. For example, the FIFO reader reconstructs the original timing groups and paired ratios.

```sh
python3 benchmarks/studies/avutil/replay.py fifo
```

Add `--details` for individual series. Use `--help` to list the replayable operations. For current codec and filter workloads, see [FFmpeg studies](../ffmpeg/README.md).

## Rebuild the original clients

The `./benchmarks/bench` recipes below use the catalog and launcher at `ffe98f2425`. Run them from the root of that checkout. [Frozen AVUtil guide and sources](https://github.com/vive-code-lang/vive/tree/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/studies/avutil)

Run `./benchmarks/bench coverage --area avutil --details` to find the original study and its native cases. The checked programs come from the Vive FFmpeg port. Clang++ and Rust controls use the same inputs, outputs, refusal observations and marked scope.

    ./benchmarks/bench check 'avutil-*' --before ../vive-before --after ../vive-after
    ./benchmarks/bench run avutil-buffer-mask-gated avutil-buffer-mask-ungated --quick
    ./benchmarks/bench diagnose avutil-fifo-fltp-97
    ./benchmarks/bench study avutil-combined-frame-pool --before-core ../vive-before/core
    ./benchmarks/bench study avutil-sample-placement --details

## Native calls

| Operation | Timed work | Observable inputs and outputs |
| --- | --- | --- |
| FIFO | Write and read the ring, including a wrapped boundary | Byte stream, fixed-width frame, packed s16 or planar float, 97/1,024 samples, residual elements, unchanged guard bytes |
| AVBuffer | Allocate, clone, release, detach, resize or replace references | Aliasing, data image, reference count, final writable state, shared and unique resize, sliced-view replacement and allocation refusal |
| Sparse AVBuffer slots | Scan 64 reference slots and release six live ones | Matches the observed low fraction of populated slots. Gated and ungated calls use the same slot distribution |
| AVFrame | Execute the checked cleanup procedure on a prepared owned frame | Empty frame, three video buffers, or eight fixed plus two extended audio buffers, metadata and final reset |
| AVBufferPool | Return one buffer to a live cache or destroy the final cache | Lock/unlock, atomic release, list of seven cached entries and last-owner callbacks |
| Symbolic channels | Parse, render or describe one channel | Official vocabulary, base-zero numeric grammar, signed and unknown IDs, exact string bytes, short output and overflow |
| Sample formats | Compute the packed/planar layout or copy/clear one plane | Sample type, alignment, overlap direction, full output and padding bytes, zero-count and overflow refusal |

The native AVBuffer fixture times the checked reference procedures with libc byte-copy and zeroing leaves. The public AVBuffer registration links the checked byte exports. The AVFrame and AVBufferPool native fixtures model the resource slots used by their checked exports. The registered clients below exercise FFmpeg's public objects, allocators, mutexes and callbacks.

## Public stages

`registered.py` builds the needed portion of pinned FFmpeg 8.1.1 and caches it. The first build needs network access, Clang and Make, and a Vive compiler checkout. Use `--source PATH` with an extracted copy of the pin and `--stock-build PATH` with a matching FFmpeg build to reuse an existing setup. Use `--core PATH` and `--before-core PATH` to select the two compiler and runtime directories. The study can build a missing nativeC with `--lake PATH`. For a portable compiler bundle, pass its recorded Git revision with `--revision REV` or `--before-revision REV`. An earlier portable compiler with locally embedded exports also needs `--before-tools DIR`, the directory containing that issuer’s `local_exports.py` and `local_exports.h`.

The default run registers external checked C and locally embedded checked C against the same upstream host and compares both with stock FFmpeg. `--before-core` adds both registrations for the earlier compiler. `--linkage external-o3` and `--linkage lto` exercise the other compiler layouts. The fresh LTO profile uses the platform Clang linker. The archived compiler cohorts also preserve the explicit LLVM 18 link/opt/llc and GCC experiments. LTO needs a compatible linker. `--out DIR` retains each executable, host object and generated checked C for inspection.

Each fresh process executes 32 operations or frames, 512 FIFO exchanges or 2,048 channel calls by default. The original frame-pool client holds eight frames live, with 65×33 three-plane video and ten-channel planar audio. Each balanced block runs all selected arms, rotating their order. JSON output gives raw process and marked stage clocks, FIFO thread CPU time, paired stage ratios with their usable block counts, matched payload/count observations and undefined checked symbols in the patched host units. Use `--cpu N` to pin clients on Linux. Increase `--count` or `--blocks` to study a noisy difference.

## Public rational arithmetic

    ./benchmarks/bench study avutil-rational-public --archive
    ./benchmarks/bench study avutil-rational-public --before-core ../vive-before/core --out /tmp/vive-rational
    ./benchmarks/bench study avutil-rational-public --built /tmp/vive-rational --calls 8192

The public clients call all ten out-of-line functions in FFmpeg’s `libavutil/rational.c`. Each client warms its operation on the original 1,024 media-clock inputs, then times four passes by default. Before timing, every provider must match the stock numerator, denominator, packed float or nearest index for every input, including the exactness flag for `av_reduce`. The result includes monotonic wall time, thread CPU time, paired ratios, context switches and checksums. Use `--variants selected released` to compare the selected reducer with the original source alone. Use `--operations av_add_q av_sub_q av_reduce av_mul_q --variants selected gcd-swap-control` to isolate the checked GCD swap step on the same public inputs.

The checked source variants retain the original Stein GCD, quotient shortcuts and portable bit-count screens. Fresh clients compile each variant with the issuer you select. The default stock SDK uses `-O3` and keeps target features such as fast bit counts enabled. A supplied `--stock-build` uses its own flags for both public C objects. The archive retains the original split integer/IEEE providers, the historical compiler-only arm and 2,180 process receipts across five cohorts. Pass both `--released-core` and `--released-ieee-core` to add the original split-provider arm to a fresh run. The FFmpeg-derived Vive modules retain their original notices and LGPL-2.1-or-later terms. [FFmpeg license](../../../ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1)

## Archived measurements

The compressed evidence retains the original timing tables, callback counts and compiler or placement reports. `replay.py` recomputes clock medians and paired ratios, including matched byte counts where the raw samples carry them. Use `--details` to inspect individual series. Channel-map CPU time, decoder/encoder process time, symbol masks and ELF placement belong to their original complete-program scopes.

The [coverage records](../../coverage/avutil.json) identify each development revision. The [FFmpeg license](../../../ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1) applies to the retained upstream/adapted LGPL source, headers and patches. Other original Vive contributions retain their file notices and the [project licensing terms](../../../docs/licensing.md).

## Complete FFmpeg commands on Linux

The CLI studies build the original FFmpeg filters, codecs and format handlers into a stock executable. Each checked arm relinks that exact executable's object list with the selected AVUtil provider units. The first invocation caches the stock build, generated C, native objects and binaries. Later invocations reuse them.

    ./benchmarks/bench study avutil-cli-audio-fifo --before-core ../vive-before/core --cpu 4
    ./benchmarks/bench study avutil-cli-buffer-mask --before-core ../vive-before/core --blocks 8
    ./benchmarks/bench study avutil-cli-frame-pool --before-core ../vive-before/core --json /tmp/frame-pool.json
    ./benchmarks/bench study avutil-cli-channelmap --before-core ../vive-before/core
    ./benchmarks/bench study avutil-cli-sample-placement --before-core ../vive-before/core

These experiments require Clang, Make, NASM on x86, and Linux ELF binutils. The placement study uses the original x86-64 five-byte assembly witnesses. `--stock-build DIR` reuses a configured static FFmpeg 8.1.1 build with `ffmpeg_g`, its link objects, the required filters, and `libavfilter/framepool.o`. Use `--source DIR` with the matching source. The default configure flags are in [command_products.py](command_products.py).

Each timed process runs through input, decoding, filtering, encoding, output and flush. Preflight compares every output byte. The FLAC arms must also decode to the authored mixed PCM. Measured runs check byte count and ending media timestamp, and record child user/system CPU and elapsed time. A separate instrumented executable counts calls into the actual checked exports. Same-image reference and transfer masks record which public calls took each implementation. The frame/pool profile separately measures its original stage clients and compiler exports. The ELF placement profile reports the addresses and dynamic imports of each real linked binary.

The [November 2 Linux receipts](evidence/commands-linux-2026-11-02/) cover 1,272 complete FFmpeg processes and 672 marked stage processes on a Xeon Platinum 8573C. Eight paired blocks used CPU 39 with the `b5df8260c` and `c6014b6e7` Core issuers. The suite source was the working AVUtil change over `cda82d2d4`. Each report contains the full command, output bytes, ending timestamp, raw clocks, paired medians and quartiles, checked call counts, build timings and product sizes.

In the checked 19-frame video job, the ungated post-unification adapter entered `vive_buffer_unref` 4,638 times. The adopted empty-slot gate reduced this to 454 calls with the same 81,510 output bytes. The plain stock relink was byte-identical to the stock binary. The five-byte PLT witness added `__stack_chk_fail` and moved `swr_convert` 16 bytes relative to the five-byte return witness. The timing records preserve the separately linked and same-image comparisons.
