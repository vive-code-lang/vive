# FFmpeg FIFO scalar and copy-map programs

These studies compare the FFmpeg 8.1.1 FIFO against two checked versions in its public caller. The earlier port is `d969caad`. The corrected `b2d49672` port also accepts borrowed internal transfers and preserves live callback updates.

```sh
./benchmarks/bench study ffmpeg-avfifo-copy-map-resident
./benchmarks/bench study ffmpeg-avfifo-copy-map-cli
./benchmarks/bench study ffmpeg-avfifo-copy-map-original-blocks
./benchmarks/bench study ffmpeg-avfifo-copy-map-resident --full --rotation 0 --cpu 92
./benchmarks/bench study ffmpeg-avfifo-copy-map-cli --full --rotation 0 --cpu 92
```

Set `--cpu` to an available physical CPU on your Linux x86-64 host. The source builder uses Lean 4.19.0, GCC 13 and Clang 18. It restores the scalar issuer `bbcd01db` and integrated copy-map issuer `1352bcf8` from their public recipes. To reuse a prepared FFmpeg 8.1.1 SDK, run `python3 benchmarks/studies/avutil/fifo_copy_maps/prepare.py --cache CACHE --source FFMPEG_SOURCE --stock-build FFMPEG_BUILD` and pass the same cache to the studies. The original experimental map issuer was `copy-map-01` on `2165fc42`. Its integrated qualification covered the eight initial and nine corrected exports. The fresh build matched those 17 integrated C files and GCC objects byte-for-byte. Across scalar and map, only `fifo_write_data` and `fifo_peek_data` change.

The resident client keeps four live FIFO elements. It runs 1,024 untimed exchanges, then times the public write/read batch with `CLOCK_MONOTONIC_RAW` and records thread CPU time and process context switches. The full run uses the recorded batch sizes for stream indexes, frame pointers, and packed s16 or planar float stereo at 97 and 1,024 samples. A debugger trace follows the corrected audio client through `av_audio_fifo_write` and `av_fifo_write` into the checked export. Each port and arm passes the upstream FIFO test and the independent public model with 29,400 operations and 2,446,926 checked bytes. The corrected model also exercises 18 borrowed transfers and six live callbacks.

The separate CLI study runs the original complete `aloop` graph. Its full input has 262,147 signed-16 stereo frames and repeats a 131,071-frame window 12 times. Each stock, scalar and map program must produce all 7,339,996 packed bytes and 14,679,992 planar bytes before clocks start. The timed children include startup and output accounting. They retain wall time, process user and system CPU, switches, bytes and output progress. The quick graph uses 4,099 input frames, a 733-frame window and two repetitions. The quick resident selects the stream index and 97-sample packed audio cases with 4,096 measured exchanges. On the qualification host the two warm selectors took 0.19 and 0.49 seconds.

The original operator retained 432 resident and 72 complete-command intervals. Regrading those 504 processes reproduces the three medians and the median and inclusive quartiles of both paired ratios in all fourteen rows. The first fresh rotation follows the same 504 arm, case and group positions. The second shifts the balanced order by one group. The table reports paired medians. Each lower ratio is faster for the copy-map. The qualification JSON retains units, absolute medians, quartiles, validation counts and host metadata. The compressed report retains every fresh process, including the two resident repeats that observed one busy scheduler tick on the sibling CPU.

| Port | Case | Original map/stock | First map/stock | Second map/stock | Original map/scalar | First map/scalar | Second map/scalar |
|---|---|---:|---:|---:|---:|---:|---:|
| d969caad | stream_index | 1.355 | 1.347 | 1.347 | 0.985 | 0.964 | 0.964 |
| d969caad | frame_pointer | 1.468 | 1.428 | 1.430 | 0.865 | 0.864 | 0.836 |
| d969caad | s16_stereo_97 | 1.464 | 1.497 | 1.534 | 0.094 | 0.094 | 0.094 |
| d969caad | s16_stereo_1024 | 1.091 | 1.093 | 1.089 | 0.029 | 0.030 | 0.030 |
| d969caad | fltp_stereo_97 | 1.589 | 1.630 | 1.646 | 0.086 | 0.086 | 0.085 |
| d969caad | fltp_stereo_1024 | 1.116 | 1.113 | 1.109 | 0.029 | 0.029 | 0.028 |
| b2d49672 | stream_index | 1.335 | 1.326 | 1.329 | 1.023 | 1.000 | 1.005 |
| b2d49672 | frame_pointer | 1.388 | 1.383 | 1.380 | 0.863 | 0.839 | 0.842 |
| b2d49672 | s16_stereo_97 | 1.422 | 1.481 | 1.468 | 0.111 | 0.111 | 0.110 |
| b2d49672 | s16_stereo_1024 | 1.091 | 1.092 | 1.092 | 0.038 | 0.038 | 0.038 |
| b2d49672 | fltp_stereo_97 | 1.525 | 1.564 | 1.556 | 0.101 | 0.100 | 0.099 |
| b2d49672 | fltp_stereo_1024 | 1.117 | 1.112 | 1.113 | 0.038 | 0.038 | 0.038 |
| b2d49672 | packed | 1.000 | 1.014 | 0.998 | 1.197 | 1.254 | 1.236 |
| b2d49672 | planar | 1.002 | 1.005 | 1.005 | 0.651 | 0.656 | 0.666 |

The registered audio batches show large savings over the scalar copy. The corrected complete packed CLI stays near stock and takes longer than scalar. The planar CLI stays near stock and takes less time than scalar. The two reported rotations used CPU 92 of the Xeon and measured zero busy ticks on sibling 93 in all four intervals. The original three-role rows are in `b3194417e:core/bench/optimizer/copy-runs/fifo-cells.tsv`. The later `99965a595` callback and word-copy comparisons use their own products.
