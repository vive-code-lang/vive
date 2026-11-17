# Rendering AVOption values

`--enable-libvive-opt-render` installs the checked `av_opt_get` path in FFmpeg 8.1.1. Surface selects the formatter for each descriptor, spells durations and booleans, encodes binary data as uppercase hex, and decides when to publish an allocated result. Array formatting uses the same element renderer. Its caller handles array separators and escaping. FFmpeg supplies descriptor lookup, channel-layout and dictionary descriptions, allocation, logging, and the C varargs calls to `snprintf`.

A string, dictionary, or binary allocation failure leaves the caller’s previous pointer intact. If the final copy from a scalar’s scratch buffer fails, the caller receives a null pointer. Empty arrays also expose their null result before an empty-string allocation is attempted. The [public client](public.c) exercises these cases with `av_max_alloc`, along with `AV_OPT_ALLOW_NULL`, object and child lookup, escaped strings, and a truncated double.

## Comparison with FFmpeg 8.1.1

The M5 and Xeon builds replaced `libavutil/opt.o` in the host’s stock archive and relinked its configured applications. Each replacement object imported all five checked roots. A separate M5 build also applied the complete patch, configured with the provider enabled and passed `make fate-opt` from a clean build directory. The following results compare against stock on the same host.

| Workload | M5 arm64 | Xeon x86-64 |
| --- | --- | --- |
| Original `fate-opt` runner and reference | 520 lines, 22,165 bytes | 520 lines, 22,165 bytes |
| Public getter client | 85 lines, 2,487 bytes | 85 lines, 2,487 bytes |
| Private element formatting | 4,300 cases, 180,000 bytes | 4,300 cases, 180,000 bytes |
| H.264 `ffprobe -show_streams -of json` | 1,519 bytes | 1,601 bytes |
| One decoded H.264 frame, `ffmpeg -f framecrc` | 173 bytes | 173 bytes |
| H.264 decoder help from ffmpeg / ffprobe | 803 / 777 bytes | 803 / 777 bytes |
| Unrecognized ffmpeg option | Exit 8, 89 diagnostic bytes | Exit 8, 89 diagnostic bytes |

Both counterparts exited 0 for the successful workloads. FFprobe reported the decoder’s exported `is_avc` and `nal_length_size` options. The public client also matched the deprecation warning after normalizing its process address. The [private client](element.c) covers 4,096 durations, constant formatting with a truncated buffer, four floating-point rounding modes and a 32-channel custom layout. A first comparison exposed FFmpeg’s spelling of `INT64_MIN + 1` as `-INT64_MAX`; the public client retains that case.

The public client and original FATE test also passed with ASan and UBSan on both hosts. These runs instrumented the client, checked roots and replacement translation unit. The rest of each host’s FFmpeg archive came from its stock build. Apple Clang provided the M5 sanitizer runtime, and GCC provided the Xeon runtime.

To rerun the public comparison against configured builds, build `fate-opt` in each tree and run the shared [public-client comparator](../compare_client.py) with `public.c`, `--stock`, `--vive` and `--work`. The private client includes the selected tree’s `opt.c` through the `OPT_SOURCE` compiler definition and links against that tree’s libraries. The command comparisons use the [baseline H.264 stream](../../results/h264-idct/streams/baseline.h264).
