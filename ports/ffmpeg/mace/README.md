# MACE3 and MACE6

FFmpeg’s registered QuickTime MACE decoders use Vive for channel admission, packet grouping, sample reconstruction and predictor state across packets.

The adapter retains FFmpeg’s public codec registration, AVFrame allocation and planar sample buffers. Stock FFmpeg remains the comparison for both names.

The Vive source and adapter come from the signed-halfword implementation at `93d69e40714117c46c67b37aca35c0bb95f8856a`. The two C programs exercise FFmpeg’s public API. One replays packet-size errors, allocation refusal and recovery. The other retains a decoded frame across decoder teardown.

## Reproduce

Use a built Vive Core compiler, Clang, NASM, an FFmpeg 8.1.1 source archive rooted at `FFmpeg-239f2c733de417201d7ad3b3b8b0d9b63285b2b1`, and the four original MACE samples in FATE’s `qt-surge-suite` directory. Run from the repository root. The directory passed to `--out` contains both applications.

```sh
python3 ports/ffmpeg/mace/build.py stock --archive "$ARCHIVE" --out "$OUT" --cc clang
python3 ports/ffmpeg/mace/build.py vive --archive "$ARCHIVE" --out "$OUT" --cc clang
python3 ports/ffmpeg/mace/check.py --build "$OUT" --samples "$SAMPLES" --out "$OUT/observed" --cc clang
```

Add `--local-exports` to the Vive build to compile the checked functions into FFmpeg’s decoder translation unit. The default links the same functions from a static archive. The ordinary combined media build discovers the provider in `upstream/packages/mace.py`.

The reader runs the four upstream `fate-qt-mac*` targets against each application and compares decoded PCM, FFprobe packet/frame records, retained frames and packet-error histories. To test pipes it uses FFmpeg’s own `qt-faststart` to relocate each original movie’s metadata. It retains all outputs and writes `results.json`.


## Measured results

Both source origins and the ordinary combined build passed the upstream QuickTime FATE targets in stock and Vive mode. All three pairs produced the same 25 outputs per application. On Linux x86-64 with Clang 18.1.3, the median elapsed time for a whole decode was 12–19% lower for MACE3 and 3–5% lower for MACE6 in the portable benchmark. Guest instruction counts varied by linkage and codec, from about 1.3% lower to 4.5% higher than stock. The result records exactly these two decoder names. [Per-movie results](qualification.json)

With Valgrind installed, run the benchmark on one physical core using the outputs from `check.py`. It checks every decoded PCM stream and retains the individual process times and Callgrind profiles.

```sh
python3 ports/ffmpeg/mace/bench.py --build "$OUT" --samples "$SAMPLES" --observed "$OUT/observed" --out "$OUT/timing"
```
