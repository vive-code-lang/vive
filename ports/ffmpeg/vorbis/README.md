# Built-in Vorbis I

The registered `--enable-libvive-vorbis` package supplies FFmpeg 8.1.1's built-in encoder, decoder, shared codebook and floor routines, inverse coupling and public packet-duration parser. Clients use the ordinary `vorbis` codec name and `av_vorbis_parse_*` API. The encoder retains FFmpeg's experimental stereo profile. Setup decoding supports floors 0 and 1, all three residue types and chained streams. The duration parser reads modes from the end of a borrowed setup packet without allocating a reversed copy.

The C adapters handle FFmpeg structures, allocation, logging, queues, Xiph header splitting, bit I/O, VLC access and transform/DSP calls. The registered audio codebook packages supply the immutable tables. Ogg framing and the external libvorbis wrapper have their own implementations.

## Build and iterate

The [combined builder](../upstream/media.md) discovers the [package](../upstream/packages/vorbis.py). To isolate the codec, start from the repository root with the pinned FFmpeg codeload archive in `$ARCHIVE`, a fresh absolute scratch directory in `$WORK`, and the official FATE sample tree in `$SAMPLES`. Use Clang and install NASM for x86. Initial setup builds the two commands once.

```sh
(cd core && lake build nativeC)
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

After editing a Surface module or adapter, run this command from the same shell. It rebuilds the Vorbis archive with independent modules in parallel, relinks the commands, checks that all five caller objects reference their declared workers, and runs the decode, encode and chained-copy FATE cases. For a combined build, pass its `link/providers/vorbis` directory as the archive destination.

```sh
python3 -m vorbis.build "$WORK/link" --smoke "$WORK/build"
```

## Qualify

Use an independent stock 8.1.1 build at `$STOCK` with the same host and codec options. Capture stock once. The comparison covers complete float PCM, frame timestamps and boundaries, deterministic Ogg bytes, packet metadata, truncated setup, mode parsing, reset and error returns. The import check detects a stale build that compiled the stock files for both sides.

```sh
python3 -m vorbis.check capture --build "$STOCK" --samples "$SAMPLES" --out "$WORK/ref" --fate
python3 -m vorbis.check capture --build "$WORK/build" --samples "$SAMPLES" --out "$WORK/candidate" --fate
python3 -m vorbis.check compare "$WORK/ref" "$WORK/candidate" --out "$WORK/parity.json"
```
