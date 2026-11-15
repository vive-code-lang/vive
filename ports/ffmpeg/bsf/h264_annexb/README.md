# H.264 MP4 to Annex B

Select `h264_mp4toannexb` to convert length-prefixed H.264 packets to Annex B. Vive reads all four NAL length widths, caches SPS and PPS groups, inserts them before the appropriate IDR or buffering-period SEI, and chooses three- or four-byte start codes. Already start-coded packets retain their original buffer reference. FFmpeg supplies native allocations, packet properties and reference counts. [Packet conversion](wire.vive) [Ownership and replacement](filter.vive)

A new codec header and both parameter-set caches are installed together. When an allocation fails, the old configuration remains usable. In upstream 8.1.1, a forced failure while replacing the cache can leave its old allocation paired with a new length or free the cached SPS. The public client records the stock process separately when a subsequent IDR reads the damaged cache. [Public grader](check.py)

Build Core's `nativeC` target, set `ARCHIVE` to the codeload archive of FFmpeg's pinned revision, and set `BUILD` to a scratch directory. Run from the repository root.

```sh
port=ports/ffmpeg/bsf/h264_annexb
python3 "$port/build.py" stock --out "$BUILD" --archive "$ARCHIVE"
python3 "$port/build.py" vive --out "$BUILD" --archive "$ARCHIVE"
python3 "$port/check.py" --build "$BUILD" --work "$BUILD/public" --recovery
```

Passing `--local-exports` to the Vive build compiles the checked functions in the registered FFmpeg translation unit. `--sanitize` enables address and undefined-behavior sanitizers. The fault-injecting public client uses GNU linker wrappers. The media grader accepts the original FATE sample directory and genuine MOV files. [Build options](build.py) [Media grader](media.py) [Source interventions](controls.py)

The earlier Linux qualification exercised 296 public contexts, five original FATE targets and 14 MOV files. Stock and Vive agreed on 3,141 output packets, 23,802,760 Annex B bytes and 2,137,164,288 decoded bytes. In the earlier caller-local Clang 18 products, the registered filter cost 1.129× and 1.011× stock CPU time on the small and large originals. The complete commands measured 1.001× and 0.995×. Those timings belong to the earlier products. [Benchmark driver](bench.py)
