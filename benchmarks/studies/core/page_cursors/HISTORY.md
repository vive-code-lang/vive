# Local byte cursors

The original experiment copied six-byte mixed-endian records into a payload span and a separate marker span. A short source, short destination, full marker span or rejected tag can stop conversion after part of the current record has already been written. The eight retained page tapes include those boundaries and exact expected bytes. The [native case](../../../cases/core/optimizer/mixed_endian_page/case.toml) uses the same workload for pre-unification Vive, post-unification Vive, Clang C++ and Rust.

The historical compilers used two distinct optimizations. `0ecfb9c84` calculated the number of whole records that fit across all spans, then entered a checked fast loop for that prefix. The experimental lowering also kept indirect word cursors in locals during the fast loop and published them at each exit. The final `e0973beb7` retained the earlier lowering for two-field loops with one indirect cursor. That choice preserved the earlier PAM and MP3 C units while keeping the multi-field page optimization.

## Replays

| Study | Default | Full original workload |
| --- | --- | --- |
| `core-page-cursor-products` | One record, eight roles | Eight page tapes, direct and common checked wrappers, Clang C++, Rust, tuned C++ and a repeated-image control. 2,048 fresh timed processes. |
| `core-page-cursor-source-forms` | Two indirect cursors, one record | Five source declarations, four page shapes, three roles. 1,440 fresh timed processes. |
| `core-page-cursor-c-mechanisms` | One record, six worker interventions and two controls | Six tapes compare the original worker, countdown, whole-worker cursor locals, their combination, fast-loop-only locals, fast-loop locals plus countdown, tuned C++ and a repeated baseline. 1,536 fresh timed processes. |
| `core-page-cursor-media` | One 176 × 144 8-bit PAM frame | Four PAM maxima under Clang `-O2` and `-O3`, plus complete fixed MP3 file and stdin jobs against independently acquired release and Git SDK oracles. 1,296 fresh timed processes. |
| `core-page-cursor-issuer-cost` | One parent/final `mp3_reorder` compiler pair | Seven original exports. Parent/broad and parent/final each use ABBA order under Callgrind. An optional pre/post pair measures the same requests on the selected compilers. |

```sh
./benchmarks/bench study core-page-cursor-products -- --cell one
./benchmarks/bench study core-page-cursor-source-forms -- --list
./benchmarks/bench study core-page-cursor-c-mechanisms -- --cell wide-page --blocks 8
./benchmarks/bench study core-page-cursor-products -- --full --check-only --conformance
./benchmarks/bench study core-page-cursor-issuer-cost -- --full \
  --before-core /path/to/before/core --core /path/to/after/core
```

`--artifacts DIR` retains the actual C, objects, shared libraries and diagnostic profiles. `--report FILE` records the observations. The page and PAM drivers use process CPU and monotonic elapsed time inside each fresh child. The MP3 driver records complete child user plus system CPU and elapsed time, along with the time inside 383 calls to `vive_mp3_hybrid_frame`. It checks every PCM byte. The original `pipe` selection passes the same file through the program’s stdin path.

`--pair broad`, `--pair final` and `--pair pre-post` select an individual compiler comparison. The fast compiler replay counts one complete process per issuer. `--full` preserves both original ABBA orderings.

The first run builds the selected historical issuers using Lean 4.19. The [source bootstrap](history.py) restores public `a0559ad92`, applies the compiler/runtime delta to `0ecfb9c84`, then rebuilds the broad and final cursor lowerings. Set `--cache DIR` to reuse these products. `--packet DIR` selects the preserved original Linux executables when the extracted `local-byte-cursors` packet is available. Both paths use the same frozen program inputs.

The full MP3 job needs FATE `mpegaudio/extra_overread.mp3`. Supply `--sample FILE --official-ffmpeg BIN --git-ffmpeg BIN` to regenerate independent fixed-decoder PCM with FFmpeg 8.1.1, or pass `--packet DIR` to reuse the two retained originals. The checked decoder is built from the public port and its table generator at `400cf892c`. PAM calls its checked export directly. The MP3 clock wraps the hybrid stage inside the complete standalone fixed decoder. The VCR1 compiler probe uses the original shipped R39 E72 program and the three exact decoder-plane inputs at `407e65755`. The VCR1 source retains its LGPL-2.1-or-later notice.

`--conformance` checks all 4,020 original machine and adversarial tapes under Clang and GCC. It separately exercises 1,080 private cursor histories under the original parent and selected lowerings, including 73 faults after a completed lap. The 542 zero-offset histories also check the public wrapper’s status, returned words, mutated bytes and guards.

The [marked counter](counters.py) runs the stock shared libraries directly, outside setup and output checking. The [matched comparison](matched.py) links current, historical and manual worker bodies behind one current admission wrapper. It can vary code placement in 16-byte steps and checks all eight tapes before sampling each image.

The two selected Xeon/Rust gaps use the same checked complete-record prefix and partial-write exit. [Issue #237](https://github.com/vive-code-lang/vive/issues/237)
