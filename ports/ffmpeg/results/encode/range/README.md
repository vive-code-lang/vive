# Full-range YUV to MPEG-4 levels

Implementation correction: historical `map` results here used a compiler-generated C loop that bypassed the checked map body. Core `fc13a806` removes that path and compiles the ordinary checked source. The recorded measurements and source-token counts retain their named revisions; they do not establish current-source performance or completion of the native-Vive migration. [Current native boundary](../../../../../core/runtime/README.md)

FFmpeg’s MPEG-4 encoder accepts limited-range YUV. For full-range progressive 8-bit YUV420P, Vive now converts the writable packed packet in place with two ordinary byte maps. Luma and chroma use different coefficients. For example, FFmpeg maps chroma 37 to 48 and 218 to 208. Rounding the nominal 224/255 scale to the nearest integer gives 49 and 207. The selected maps contain 205 source tokens including comments under both `o200k_base` and `cl100k_base`. [Checked code](../../../encode/range.vive) · [Independent native oracle](../../../encode/range_oracle.c)

| Stock FFmpeg comparison | Frames | Active Y/U/V bytes | Mismatched bytes |
|---|---:|---:|---:|
| Apple arm64, native and forced scalar | 10,792 | 56,477,462 | 0 |
| Linux x86-64, native and forced scalar | 10,792 | 56,477,462 | 0 |
| Separate Linux sweep, 42 geometries and five pixel patterns | 279,552 | 388,370,944 | 0 |

The shared checker exercised all 256 input codes at each position in the selected small geometries. It also varied unaligned starts, padding, metadata and real image sizes up to 1920×1080. Each host checked 26 accepted calls and six refusals that preserved the output. A separate instrumented stock relink observed real NEON and AVX2 calls, as well as their generic scalar counterparts. [macOS data](macos-arm64.json) · [Linux data](linux-x86_64.json) · [Independent Linux cells](linux-all-cells.tsv) · [Dispatch observations](qualification.json)

The maps from `bc7a772` were tested directly with Core `4f00885`. Core `427195f` emitted identical C for both maps and reproduced the macOS differential report with only the recorded compiler revision changed. The complete command at `0b7c703` matched the frozen libswscale version at `54d3812` on packet bytes, metadata and decoded pictures, including a full-range code sweep. The Linux archive path in the independent receipt is represented by `$PINNED_FFMPEG_STOCK`. [Linux environment and comparison](linux-independent.json) · [Complete command results](../scheduler/)

This qualification covers equal dimensions, progressive 8-bit 4:2:0 and the pinned color-range transformation. It makes no timing claim for an isolated map. To replay on another host, build FFmpeg `n8.1.1` with libswscale, then run `ports/ffmpeg/encode/range_check.py --stock-build DIR --native-c CORE_NATIVE_C --compiler-revision REV --runtime CORE_RUNTIME`. [Replay script](../../../encode/range_check.py)
