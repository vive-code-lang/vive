# Standalone fixed-volume WAVE command

`ffmpeg-wave-volume` reads a stereo 8 kHz G.711 µ-law WAVE file, decodes samples to signed 16-bit PCM, multiplies them by 128/256, encodes µ-law and writes a new WAVE file. The original standalone `vive-ffmpeg` uses its ordinary default build. The C host owns argument parsing, file and pipe access, scratch storage and block dispatch. Checked Core procedures parse the WAVE geometry, write the RIFF header and INFO metadata, convert G.711 samples and apply the gain. The stock control uses FFmpeg’s registered codecs, filter graph and scheduler.

The bounded run reads 65,536 physical bytes containing 32,739 stereo frames. The original second input contains 16,777,216 bytes and 8,388,579 frames. Both commands receive the same regular input and output paths. The parent clock starts immediately before launching the process and stops after exit. Each process closes its output. The receiver unlinks the previous output before starting the clock and checks every output byte afterwards. The original runner and the public fixture generator are byte-identical. [Original fixture and command](../../../../ports/ffmpeg/wave/volume_pipeline.py)

The original default build also links its normal image and format modules. The public reconstruction retains 215 files opened by the default build at `2e61fd66f`, its original comparison runner and the libwebp notice. It also retains the 138 source, runtime and build files for the `4081eca7f` Core issuer. The two public bases are `ec5c3d6a2` and `80025b367`. [Application sources](provider.json) · [Issuer sources](issuer.json)

## Prepare and run

Use an x86-64 Linux host, a public Vive Git checkout, Lean 4.19, Python 3.12, GNU Make, NASM, Clang 18, zlib and SDL2 development headers. Set `FFMPEG_SOURCE` to an extracted n8.1.1 source tree at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The preparer reconstructs the original Vive application and issuer from public Git objects. `--sources-only` stages those sources. `--stock PATH` reuses a previously built full stock executable. [FFmpeg n8.1.1](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1)

```sh
export VIVE_WAVE_PIPELINE="${TMPDIR:-/tmp}/vive-wave-pipeline"
python3 benchmarks/studies/ffmpeg/wave_pipeline/prepare.py \
  --cache "$VIVE_WAVE_PIPELINE" --ffmpeg-source "$FFMPEG_SOURCE" -j 4
./benchmarks/bench study ffmpeg-wave-volume -- --check-only
./benchmarks/bench study ffmpeg-wave-volume -- --cpu 80
./benchmarks/bench study ffmpeg-wave-volume -- --original --check-transports --cpu 80
```

Each fresh input has one complete untimed comparison before the explicit warmups. The bounded run then collects five paired samples after one warmup per program. `--original` runs both sizes with the original three warmups and 15 paired trials per program and size. `--check-only` emits no samples. `--check-transports` additionally runs the 16 original gain, saturation, metadata, empty and single-frame cases over all four file and pipe combinations, giving 64 complete output comparisons. It also compares the completed streams after both programs emit audio while stdin is still open. On Linux, `--trace-process` uses `strace` outside the timer to record exec, fork/clone, temporary files, header seeks and the regular input mapping across the three original file and pipe routes.

The historical Xeon study recorded 60 file-to-file process clocks, 64 release comparisons and 64 ASan/UBSan comparisons. Its release executable occupied 1,075,680 bytes and its full FFmpeg control occupied 26,648,840 bytes. The regular-file 64 KiB and 16 MiB medians were 1.248 and 68.593 ms for Vive, and 3.126 and 373.389 ms for stock. [Historical raw wall samples](history.json)

On a second Xeon Platinum 8573C run, the archived release and a source-built full stock control measured 1.057 and 2.766 ms at 64 KiB, then 58.014 and 305.894 ms at 16 MiB. Both the release and the archived sanitizer passed all 64 byte comparisons, the held-open pipe and both original file sizes. The full stock build used the recorded configuration and matched the historical executable size. The surviving WAVE stock receipt records the ELF size, dependencies and compiler. Its byte identity against the rebuild is unverified. A separately recovered full stock binary had the same size and additional enabled components in its configuration. Its comparison is recorded separately.

A separate clean public build reproduced the archived release byte for byte. On the qualified host the historical issuer took 181.106 seconds to build from its staged sources, the standalone provider took 20.118 seconds, and the separately configured full stock build took 170.949 seconds. The warm process samples exclude preparation. The regular-file trace mapped the entire 65,536-byte input. The pipe-to-file route sought back to patch its header. The pipe-to-stdout route emitted the 65,524-byte open-size WAVE. [Linux qualification](qualification-linux.json) · [Fresh raw samples and transport results](samples-linux.json.gz)
