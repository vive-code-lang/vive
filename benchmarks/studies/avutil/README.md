# FFmpeg AVUtil measurements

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

`registered.py` builds the needed portion of pinned FFmpeg 8.1.1 and caches it. The first build needs network access, Clang and Make, and a Vive compiler checkout. Use `--source PATH` with an extracted copy of the pin and `--stock-build PATH` with a matching FFmpeg build to reuse an existing setup. Use `--core PATH` and `--before-core PATH` to select the two compiler and runtime directories. The study can build a missing nativeC with `--lake PATH`.

The default run registers external checked C and locally embedded checked C against the same upstream host and compares both with stock FFmpeg. `--before-core` adds both registrations for the earlier compiler. `--linkage external-o3` and `--linkage lto` exercise the other compiler layouts. The fresh LTO profile uses the platform Clang linker. The archived compiler cohorts also preserve the explicit LLVM 18 link/opt/llc and GCC experiments. LTO needs a compatible linker. `--out DIR` retains each executable, host object and generated checked C for inspection.

Each fresh process executes 32 operations or frames, 512 FIFO exchanges or 2,048 channel calls by default. The original frame-pool client holds eight frames live, with 65×33 three-plane video and ten-channel planar audio. Each balanced block runs all selected arms, rotating their order. JSON output gives raw process and marked stage clocks, FIFO thread CPU time, paired stage ratios with their usable block counts, matched payload/count observations and undefined checked symbols in the patched host units. Use `--cpu N` to pin clients on Linux. Increase `--count` or `--blocks` to study a noisy difference.

## Archived measurements

The compressed evidence retains the original timing tables, callback counts and compiler or placement reports. `replay.py` recomputes clock medians and paired ratios, including matched byte counts where the raw samples carry them. Use `--details` to inspect individual series. Channel-map CPU time, decoder/encoder process time, symbol masks and ELF placement belong to their original complete-program scopes.

The [coverage records](../../coverage/avutil.json) identify each development revision. The [FFmpeg license](../../../ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1) applies to the retained upstream/adapted LGPL source, headers and patches. Other original Vive contributions retain their file notices and the [project licensing terms](../../../docs/licensing.md).
