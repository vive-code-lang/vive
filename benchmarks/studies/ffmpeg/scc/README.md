# Registered SCC reader and writer

This study counts the guest instructions executed by FFmpeg's registered SCC demuxer and muxer on the complete upstream `sub/witch.scc` caption stream. The original measurement used four full AVFormat lifetimes per observation. Its release and Git SDKs, two stock controls and single-object substitution distinguish a change in the SCC reader or writer from the surrounding FFmpeg product. The retained counts and Core source revision are in the [original qualification](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/scc/qualification.json).

Use a checkout of FFmpeg's `n8.1.1` tag, the extracted published release, and the original FATE file. The setup builds complete registered products once. Clang, GNU Make, Git, a prebuilt Vive `nativeC`, Valgrind and its development headers are required on Linux. The sample is available from the [upstream FATE corpus](https://fate-suite.ffmpeg.org/sub/witch.scc), the tarball from [FFmpeg releases](https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz), and the matching revision from [FFmpeg Git](https://github.com/FFmpeg/FFmpeg/commit/239f2c733de417201d7ad3b3b8b0d9b63285b2b1).

```sh
export VIVE_FFMPEG_CACHE=/path/to/product-cache
python3 benchmarks/studies/ffmpeg/scc/prepare.py --cache "$VIVE_FFMPEG_CACHE" \
  --release-source /path/to/ffmpeg-8.1.1 --git-source /path/to/FFmpeg \
  --sample /path/to/fate/sub/witch.scc --cc clang-18 --jobs 8 \
  --issuer before b5df8260c36f9208b1617c1a51c9fc84aace0bed /path/to/before/core \
  --issuer after c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd /path/to/after/core \
  --issuer historical 38537cf9e445cd8a4919954a04583baec750022b /path/to/historical/core
./benchmarks/bench study ffmpeg-scc-lifetime --check-only
./benchmarks/bench study ffmpeg-scc-lifetime
./benchmarks/bench study ffmpeg-scc-lifetime --full
```

All issuers compile the retained SCC procedure bodies and their original shared helpers. The unified frontend makes storage available implicitly, so the setup omits the explicit `import storage` declarations in its view of those modules. The build manifest lists the affected files. Both source SDKs retain their own pristine and independently rebuilt stock products. Each checked SDK uses FFmpeg's normal `--enable-libvive-scc` registration, the original seven exported policy roots, and the subtitle decoder's header ownership patch. Each native-unit client places just the original reader or writer object before its matched checked SDK at link time.

The full correctness check includes FFmpeg's original `fate-sub-scc` and `fate-sub-scc-remux` targets, 17 public packet/transport/callback cases, and the 576-byte decoded ASS header over file and stdin. These run outside the instruction-count interval. FFmpeg continues to own packet allocation, queued caption storage, AVIO and CEA-608 decoding.

The Linux qualification rebuilt the client around the original AVFormat jobs. It checks timestamps, durations, file positions, flags and all caption bytes on each read. Each write checks the complete remuxed file. The named Callgrind dump ends before instrumentation stops. The replay reads its `Ir` event total and retains the original published observations separately.

On a Xeon Platinum 8573C, four complete jobs with the release SDK used 20,414,494 stock reader instructions and 13,880,660 stock writer instructions. The pre- and post-unification issuers both used 7,221,173 and 2,926,160 respectively. The Git SDK also matched across issuers, with 7,221,077 reader and 2,926,160 writer instructions. All seven policy objects were identical across unification. Substituting the original SCC translation unit returned the instruction count to within 0.01% of the stock control. The default took 0.56 seconds and the complete 32-cell run took 11.25 seconds after setup. [Qualified observations and original counters](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/ffmpeg/scc-lifetimes.json.gz)
