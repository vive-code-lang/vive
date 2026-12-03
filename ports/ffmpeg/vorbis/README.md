# Built-in Vorbis I

The registered `--enable-libvive-vorbis` package supplies FFmpeg 8.1.1's built-in encoder, decoder, shared codebook and floor routines, inverse coupling and public packet-duration parser. Clients use the ordinary `vorbis` codec name and `av_vorbis_parse_*` API. The encoder retains FFmpeg's experimental stereo profile. Setup decoding supports floors 0 and 1, all three residue types and chained streams. The duration parser reads modes from the end of a borrowed setup packet without allocating a reversed copy.

The C adapters handle FFmpeg structures, allocation, logging, queues, Xiph header splitting, bit I/O, VLC access and transform/DSP calls. The registered audio codebook packages supply the immutable tables. Ogg framing and the external libvorbis wrapper have their own implementations.

## Build and iterate

To iterate in a paired build, set `OUT` to its root. From the repository root, the following command rebuilds the Vorbis package, relinks its callers and compares a short stereo encode, the PCM decoded from the stock Ogg packets and the duration parser. A mismatch saves the input for replay. Add `--samples "$SAMPLES"` to compare a FATE clip too. [Paired build](../upstream/media.md#build-and-compare) · [Package](../upstream/packages/vorbis.py)

```sh
STOCK="$OUT/stock"
BUILD="$OUT/vive"
./dev consumer ffmpeg vorbis --stock "$STOCK" --build "$BUILD"
```

### Build the provider in isolation

For an isolated candidate, set `ARCHIVE` to the pinned FFmpeg codeload archive and `SAMPLES` to the absolute FATE sample directory. Use Clang and install NASM for x86. Supply a separately configured stock build at `$STOCK` with matching host and codec options. [Source and compiler setup](../upstream/README.md#prepare-the-source-and-compiler)

```sh
(cd core && lake build nativeC)
WORK=$(mktemp -d)
BUILD="$WORK/build"
export PYTHONPATH="$PWD/ports/ffmpeg"
export SAMPLES
d="$PWD/ports/ffmpeg/vorbis"
jobs=$(python3 -c 'import os; print(os.cpu_count())')
mkdir -p "$WORK/src" "$WORK/build"
tar -xzf "$ARCHIVE" -C "$WORK/src" --strip-components=1
(cd "$WORK/src" && patch -p1 < "$d/ffmpeg.patch")
python3 -m vorbis.build "$WORK/link"
(cd "$WORK/build" && "$WORK/src/configure" --cc=clang --disable-autodetect --disable-doc \
  --disable-debug --disable-ffplay --enable-version3 --enable-zlib --enable-libvive-vorbis \
  --extra-cflags="-I$WORK/link" --extra-ldflags="-L$WORK/link")
make -C "$WORK/build" -j"$jobs" ffmpeg ffprobe
```

After editing a Surface module or adapter, run the same `./dev consumer` comparison with `BUILD` set to the isolated build directory.

The round trip exercises inverse coupling at zero magnitude. FFmpeg's scalar kernel treats positive zero as nonpositive, while its NEON and SSE kernels treat it as positive. The adapter follows FFmpeg's dispatcher and runs the corresponding arithmetic in Surface. Use `-cpuflags 0` to test the scalar rule on either host. [Coupling worker](spectrum.vive) · [Dispatcher](dsp_host.h)

For the decode, encode and chained-copy FATE smoke tests, run the following command. For the paired build, set the archive destination to `$OUT/link/providers/vorbis` and pass `$OUT/vive` to `--smoke`.

```sh
python3 -m vorbis.build "$WORK/link" --smoke "$WORK/build"
```

## Qualify

Set `STOCK` and `BUILD` to the independent reference and candidate build directories from the chosen workflow. Set `SAMPLES` to the FATE sample tree. Capture stock once. The comparison covers complete float PCM, frame timestamps and boundaries, deterministic Ogg bytes, packet metadata, truncated setup, mode parsing, reset and error returns. The import check detects a stale build that compiled the stock files for both sides.

```sh
export PYTHONPATH="$PWD/ports/ffmpeg"
WORK=$(mktemp -d)
python3 -m vorbis.check capture --build "$STOCK" --samples "$SAMPLES" --out "$WORK/ref" --fate
python3 -m vorbis.check capture --build "$BUILD" --samples "$SAMPLES" --out "$WORK/candidate" --fate
python3 -m vorbis.check compare "$WORK/ref" "$WORK/candidate" --out "$WORK/parity.json"
```

Each capture retains the exact inputs in its scratch directory. On a mismatch, the report gives the first different byte and the affected field, such as a parser result, a sample and channel within a decoded frame, or a byte within an encoded packet. With matching inputs and a successful stock probe, the comparison saves the first failing case next to the report. Replay it against the two builds from the repository root. The case includes the original media, so replay needs only the case directory and builds.

```sh
./dev replay "$WORK/parity.json.case" --stock "$STOCK" --build "$BUILD"
./dev replay "$WORK/parity.json.case" --stock "$STOCK" --build "$BUILD" --reduce "$WORK/reduced"
```

Replay exits 1 while the builds disagree, 0 when they agree and 2 for an invocation error. Reduction tries shorter prefixes ending on WAV sample frames or complete Ogg packets at page boundaries. It keeps a prefix only when stock runs successfully and the same field still differs. The command exits 0 after writing the reduced case. [Material placement guide](../../../docs/artifacts/README.md)

## Results on November 17, 2026

At Vive `596aa968f8764249ea82844578e0cac0650caba7` and FFmpeg `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`, fresh FFmpeg configurations selected the `vorbis`, `audio-codebooks` and `audio-coding-tables` packages. All five Vorbis objects imported the expected checked procedures. Each host matched stock on 51,585,168 float PCM bytes from 21 Ogg inputs, their frame records, three Ogg encodes totaling 278,183 bytes and the packet timelines. Four additional encodes using independently generated noisy and silent intervals at 22.05–48 kHz also matched. The public API trace matched on 16,557 observations, including truncated setup and mode counts from 1 to 64.

| Measurement | M5 Max, Apple Clang 21 | Xeon Platinum 8573C, Clang 18 |
|---|---:|---:|
| Vorbis FATE | 26/26 | 26/26 |
| Full configured software FATE | 5,341/5,341 | 5,343/5,343 |
| Edit, rebuild, relink and smoke, one job | 5.70 s | 6.47 s |
| Same edit and smoke, parallel | 2.45 s | 2.15 s |
| Music encode, stock / Surface | 129 / 213 ms | 259 / 446 ms |
| Music decode, stock / Surface | 54 / 71 ms | 70 / 127 ms |

Both full suites exited 0. Their scope is the three packages above with the rest of FFmpeg built from upstream. The [larger port checkpoint](../checkpoints/2026-11-17/README.md) has separate integration results.

The edit measurement is the median of three runs of the smoke command per job setting, alternating equivalent expressions in the duration parser. It includes rebuilding the whole Vorbis archive with a warm compiler and configured FFmpeg. The parallel runs used 18 jobs on M5 and 96 on Xeon. The runtime measurements are wall-clock medians of seven paired FFmpeg process runs after warmup. Encode reads the FATE stereo `luckynight` WAV once. Decode reads the stock Ogg encode six times. Both write to the null muxer. The codebook distance calculation dominated encoder samples on M5. Making its multiply-subtract expression eligible for inlining reduced the encode time from 261 to 213 ms on M5 and from 506 to 446 ms on Xeon in separate runs. Stock remains faster in both directions.

Restore the per-case results, parser traces, caller imports and timing observations with `python3 scripts/artifacts.py restore vorbis-811-registered-20261117 --from release`. All 21 files were restored and compared with the original records. [Evidence archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/vorbis-811-registered-20261117.tar.gz)
