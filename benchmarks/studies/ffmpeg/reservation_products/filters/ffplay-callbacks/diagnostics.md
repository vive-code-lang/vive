# FFplay registered instruction costs

The counts below come from the same source-built FFplay players and the same marked calls as the registered study. The profiles assign each instruction to its executing symbol and exclude inclusive callee totals. The raw source-host archive retains the profiles and the complete output witnesses. [Linux observations](qualification-linux.json)

## Long decoder option

FFplay accepts a 4,096-byte prefix followed by `:a`. Stock locates the colon with glibc’s vectorized `strchr`. The checked fallback in `play_cli_media` calls Core’s `byte_find`, which scans eight-byte match masks. The compiler inlines that clone into `opt_codec` in the selected player. A separate `strlen` supplies the checked view length.

Replacing only the emitted search clone with bounded `memchr` reduced the Git-source count from 2,032,259 to 313,041 instructions for 256 registered calls. Stock used 262,602. The official-source counts were 2,031,051, 313,052 and 262,365. Both checked implementations passed 149,952 searches on each source edition, including every tested alignment, empty views, late and absent matches, starts past the end and out-of-range needles. Stock and repaired players matched the complete option ownership and selector transcripts. The two checked players also passed the guard-page histories. The patch retains the checked miss result and never reads past the view. Run `python3 benchmarks/studies/ffmpeg/reservation_products/filters/ffplay-callbacks/controls/option_search.py --cache /tmp/ffplay-products --output /tmp/ffplay-option-control` against the prepared players. [Controlled emitted-header patch](controls/option-byte-find.patch) · [Core byte-search issue #130](https://github.com/vive-code-lang/vive/issues/130)

## Spectrum column

For 24 columns of 64 pixels, the Git stock, earlier checked and scalar checked players used 142,488, 450,696 and 319,704 instructions. The official-source counts were 142,442, 450,650 and 319,658. All three invoked 48 native AVTX transforms and matched the complete calibrated bins and locked ARGB output.

The Git scalar checked row spent 240,220 exclusive instructions in `vv_p_0`. Stock spent 66,796 in `video_display`. Both spent 73,968 in glibc `hypot`. The remaining comparison belongs to the row that loads the two complex lanes, computes their magnitudes, converts the values and stores the packed pixel. The next controlled comparison should isolate the common little-endian, two-channel row while retaining the public shape and finite-value checks. The existing tape, short buffers, dimensions, pitch, rounding modes and renderer lock refusal give the optimization a reproducible acceptance scope. [Registered spectrum-column issue #245](https://github.com/vive-code-lang/vive/issues/245)

## Visual clock

Stock used 1,852 instructions for 24 exact refresh decisions on each release SDK. The `8759ebc0` source used 7,136 and the compact `1f6cc142` source used 6,396. The compact row spent 3,204 exclusive instructions in `vive_play_visual_refresh`, 712 in the display adapter and 696 in the clock adapter. The native and checked players produced identical physical clock states. The separate 186-row guest test preserves the original changes in rounding behavior.

The compact source already groups clock fields and combines display, publication and the new interval. A further comparison can specialize the path that skips display and remove repeated word and F64 transfers across that call. It must retain the post-display interval read, the forced refresh and the disabled, video-only, no-audio and rounding histories. [Original visual clock cohorts](fixtures/historical-counters.json) [Registered visual-clock issue #246](https://github.com/vive-code-lang/vive/issues/246)
