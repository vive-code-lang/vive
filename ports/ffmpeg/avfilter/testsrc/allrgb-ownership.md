# allrgb ownership at the tested source boundary

The subject is `ff_vsrc_allrgb` from FFmpeg n8.1.1. Its public names and AVOptions remain the original `AVFilter` registration and shared source schema. The companion `allyuv` still uses the upstream scheduler and its previously qualified checked row. No other generator is selected by this change.

| Original site | allrgb responsibility and native service |
|---|---|
| `AVFILTER_DEFINE_CLASS_EXT(allyuv_allrgb)` | FFmpeg parses the original rate, duration and SAR, including aliases and defaults. Its shared original option table also excludes the geometry options for these fixed-size sources. |
| `allrgb_init` and shared `init` | Vive chooses 4096×4096, draw-once, initial PTS and frame counter zero, and reciprocates the AVOption frame rate. The bind writes FFmpeg's typed fields and callback and preserves its verbose log. |
| `FILTER_SINGLE_PIXFMT` | NativeC evaluates the checked RGB24 format name for the original singleton registration. FFmpeg negotiates and allocates its normal pixel, colorspace, range and alpha lists. |
| `allrgb_config_props` and shared `config_props` | Vive orders the native format-map service and publication of dimensions, SAR, frame rate and timebase. FFmpeg owns the link fields and pixel-descriptor table. |
| `activate` demand and duration | Vive returns precisely `FFERROR_NOT_READY` before allocation if the output is not wanted. For a nonnegative duration it uses the existing checked FFmpeg rational rescale with round-nearest (ties away), signals EOF at the original PTS, and returns zero. |
| `activate` cached branch | Vive drops the old cache before clearing reset, allocates only on a miss, publishes the owned buffer into the live native field before painting, then clones the cached image. On real allocation or clone failure the original return code, retained cache, flags and counters are visible. |
| `allrgb_fill_picture` | Vive loops over exactly 4096 rows and generates every RGB byte. The bridge supplies each AVFrame row as a checked writable span through FFmpeg's actual signed data pointer and pitch. |
| `activate` per-frame branch | Normal registered `allrgb` sets `draw_once=1`. A private real-context control forces zero and checks allocation, stamping, paint and transfer without touching or cloning the cache. |
| `activate` publication | Vive preserves incoming flag bits except the original interlace bit, sets key/I, PTS, duration one and SAR, advances the source counters before delivery, and moves its frame into FFmpeg’s real output queue. For PTS equal to `INT64_MAX`, the original native signed increment preserves the configured fatal-overflow behavior before advancing the unsigned frame count. The queue owns the frame on success and on failure. |
| shared `uninit` | Vive drops the cached native AVFrame and then the optional LUT. The native free services keep the original field pointed at its object until unref callbacks complete. The graph can disappear while caller-held images remain valid. |

At `rate=5:duration=1`, stock and selected `fate-filter-allrgb` produced five 50,331,648-byte frames. FFprobe’s lavfi input returns a 424-byte `wrapped_avframe` packet per frame on this FFmpeg ABI. A two-frame original FFmpeg CLI opened and closed two source contexts; only one reached activation. It painted once, visited all 4,096 checked rows once and activated three times including EOF.
