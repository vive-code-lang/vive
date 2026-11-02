# Registered movie encoders and decoder controls

The five studies in `benchmarks/coverage/ffmpeg-older-registered-controls.json` use the same FFmpeg 8.1.1 product builder and normal study runner described in [the registered codec guide](OLDER.md). `qualification-older-controls.json` separates source-built results, restored historical products and original work counts.

| Study | Operation and observed work |
| --- | --- |
| `loco-predictors` | Three paired source changes measure the real RGB and YUV films separately through the registered frame loop and both complete CLI transports. The original send/receive markers count guest instructions, branch events and linked function work. |
| `cyuv-stride-paired` | Hold the registered decoder, shared plane body and film packet fixed while interleaving six policy observations per block. The parent and shipping B controls use the identical function pointers. The cycles archive retained this fixed-pitch 31-block receiver. The runs comparison here uses the same fixed-pitch control with its actual providers. Supply `--input counts=benchmarks/studies/ffmpeg/reservation_products/images/cyuv-stride-paired/original-counts.json` for all 31 original blocks per geometry. |
| `cyuv-stride-allocator` | The runs allocator changes Cb linesize to 256 times 1, 3, 17, 97 or 257 while Y and Cr stay at 256. An observed build checks all 1,176 original CYUV/Aura decodes, actual disjointness calls and unequal pitches. Sixteen same-process cases and six separately linked five-arm cases retain their own work counts. `schedule.py --cache CACHE --sources SOURCES --artifacts OUTPUT` repeats the original 17-block, six-cell direct comparison. |
| `smc-encoder` | Encode the real 120-frame QuickTime movie from a seekable file and faststart stdin. Check 918,777 packet bytes, ten keyframes and every decoded RGB byte. Callgrind records only `smc_encode_frame` and its callees. |
| `rpza-encoder` | Run the original default and palette-heavy encoding options on all 146 real movie frames. Compare the complete seekable MOV, packet counts and decoded RGB555 frames. |

The same-process fixed-pitch null controls, the unequal-pitch allocator and the separately linked five-program schedule have distinct samples and denominators. Original FATE films remain external inputs.

At 257:1 Cb pitch, the 26f1f3b4 shipping policy took 0.911 times the 8958907a parent’s complete registered frame time at 512 rows and 0.893 times at 4,096 rows in the original 17-block schedule. [Finite byte-grid overlap #193](https://github.com/vive-code-lang/vive/issues/193)
