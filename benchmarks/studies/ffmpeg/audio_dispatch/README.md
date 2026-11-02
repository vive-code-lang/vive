# Registered audio dispatch

These three Linux x86-64 studies run the original volume filter, FIR callback, and AMV audio commands. One FFmpeg 8.1.1 stock build serves all three. The selected products use the same registered FFmpeg objects and relink the original Vive providers with each Core compiler.

| Study | Measured region | Observable results |
| --- | --- | --- |
| `volume` | Resident `abuffer → volume → abuffersink` graph over four prepared stereo frames per cycle | S16 and S16P, writable and shared inputs, at 160 and 4,096 samples. The original client verifies FFmpeg frame metadata and writes the complete interleaved warm output. Separate wrapped clients count accepted checked-plane calls. |
| `fir` | The selected 32-tap linear callback over 128 binary32 outputs | FFmpeg's forced-scalar and detected-FMA3 pointers resolve to their actual ELF symbols. Both checked issuers must match all 512 bytes, consumed input, next phase and next fraction. |
| `movie --full` | Complete native FFmpeg processes and separate whole-process Callgrind runs | Original film identity, film resampled to stereo 44.1 kHz, and the same conversion from already-decoded mono 22.05 kHz PCM. The checked products must reach the registered FIR. All three products and all instrumented runs match the stock PCM byte for byte. |

The default `movie` command limits the film jobs to eight output audio frames and uses the first 16,384 source samples for the fixed-PCM job. The full option decodes all 793,808 mono samples from the original 576-packet film and produces 6,350,464 resampled bytes. The original named film is publicly available in FFmpeg’s sample archive. Downloaded media stays in the product cache. [FFmpeg AMV samples](https://samples.ffmpeg.org/amv/)

## Prepare the products

Use Clang, GNU Make, NASM, Valgrind and two built Core issuers with their matching runtime headers. A Linux host whose FFmpeg runtime selector chooses FMA3 is required for `fir`. A supplied stock build must include the AVI demuxer, IMA AMV decoder, PCM S16LE encoder and decoder, volume filter, aresample filter and the static libraries. Otherwise the receiver configures one from the supplied FFmpeg source.

```sh
python3 benchmarks/studies/ffmpeg/audio_dispatch/prepare.py \
  --ffmpeg-source /path/to/FFmpeg-8.1.1 --out /tmp/audio-products --fetch-media \
  --before-native /path/to/before/nativeC --before-runtime /path/to/before/runtime \
  --before-revision b5df8260c --after-native /path/to/after/nativeC \
  --after-runtime /path/to/after/runtime --after-revision c6014b6e7
export VIVE_FFMPEG_AUDIO_PRODUCTS=/tmp/audio-products
python3 benchmarks/studies/ffmpeg/audio_dispatch/run.py volume --cpu 80
python3 benchmarks/studies/ffmpeg/audio_dispatch/run.py fir --cpu 80
python3 benchmarks/studies/ffmpeg/audio_dispatch/run.py movie --full --cpu 80
```

Select an allowed CPU on the measurement host. Use `--artifacts DIR` to retain PCM, Callgrind output and JSON. `--media FILE` accepts an existing copy of the original AMV film. The registered volume timer includes graph send/receive, the original client's frame checks and release. The separate observer includes one warm corpus and one additional cycle. The FIR timer begins after the runtime selector and correctness comparison. Movie CPU and wall time come from native child processes. Guest instruction counts and checked export calls come from separate Valgrind runs.

## Historical sources

`registered-sources.tar.gz` contains the original byte-loop volume source from `adb1d5de43078e714498d20a03d00cf4151dbfae` and the registered SWR exports, native environment/dispatch adapters, and FFmpeg patch from `a04af920b5754f74faad3773d961cdfbf0a34900:ports/ffmpeg/swresample`. The preparation step removes the retired bare `import storage` declarations from the temporary module copies and adds the original storage-profile selector at each pre-unification export root. The public FFmpeg volume patch, adapter and resident API client match their original revision. The direct FIR study uses its separately retained four modules in `core/bench/ieee/cost/inputs/fir.tar.gz`.

The original R26 film count used a broader registered FFmpeg application, public Vive `07792f6d` and candidate `c3299302`. This receiver builds the named AVI/audio feature set and substitutes the same `a04af920` SWR source across the requested pre/post issuers. Its fresh whole-process counts belong to those products. The historical R26 counts and nine-triple elapsed study remain in `core/bench/optimizer/finite-fma/{registered,elapsed}.json`. FFmpeg-derived SWR sources and patch context retain LGPL-2.1-or-later terms. The source archive contains the license.
