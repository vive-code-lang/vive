# Compact and separately spelled checked LUT channels

This study sends four 128 × 96 frames through FFmpeg’s registered RGB lookup filter. It compares the original packed map with a checked procedure that spells out each channel load, table lookup and store. The input is writable. Each of the eight external programs dispatched 384 in-place rows and zero separate-output rows in each full run. The independent oracle checks all 147,456 RGB24 output bytes or 393,216 RGBA64LE bytes per program.

```sh
./benchmarks/bench study ffmpeg-lut-channel-spelling-instructions
./benchmarks/bench study ffmpeg-lut-channel-spelling-instructions -- --full
./benchmarks/bench study ffmpeg-lut-channel-spelling-instructions -- --history
```

The normal command measures the stock and eight caller-local checked RGB24 programs. The full command adds the external programs and RGBA64LE, for 34 real marked processes. Use `--comparison historical|shipping` to select the source families, `--stage-only` to restore public sources and `--check-only --full` to verify all 34 complete outputs. On a prepared Xeon Platinum 8573C, the normal command took 6.24 s and the full command took 24.22 s.

| Caller-local registered source | Compiler | RGB24 Ir | RGBA64LE Ir |
| --- | --- | ---: | ---: |
| Stock FFmpeg 8.1.1 | Clang 18 | 522,496 | 670,020 |
| Compact product9 | b5fc50f1 | 655,468 | 1,092,344 |
| Expanded product8 | 04479ca4 | 1,098,560 | 1,339,644 |
| Compact product10 | W35 786e8562 | 654,668 | 1,092,344 |
| Expanded product11 | W35 786e8562 | 1,098,560 | 1,339,644 |
| Compact frozen pair | b5df8260, c6014b6e | 653,112 | 1,095,076 |
| Expanded frozen pair | b5df8260, c6014b6e | 1,096,252 | 1,341,996 |

The original expanded source was 6,415 bytes. The public source preparation reproduces it byte for byte. The unified source removes its retired storage import and retains the same four procedures. The build reissued the four original product roles under their recorded compilers, then issued both source forms under each frozen compiler.

Three original six-field reports cover product8 and the two W35 source forms. Six further compact reference fields come from the earlier stage-7 table. The original product9 source grade matched all 30 external and 34 caller-local artifacts to that reference. Eighteen distinct fresh measurements reproduced all 24 field occurrences, including the shared stock observations. Each old product8 row retains its original command and PID. The other two W35 source reports retain numeric totals by program, placement and format. [Original fields](original.json) · [Complete qualification](qualification.json.gz)

The same GCC 13 and Clang 18 partial-write grader ran on both original issuer families. Each reproduced all 560 compact and 560 expanded cases. Moving one RGBA64LE store before the remaining checked reads changed the visible bytes in 12 of 70 controls while preserving the returned statuses and counts.

For both frozen issuers, the expanded caller-local source costs 67.9% more on RGB24 and 22.5% more on RGBA64LE than the compact map. The independent hand-C component controls on this unretained graph measured 596,304 and 744,484 instructions. These two observations distinguish lowering a proven packed map by component from spelling each access separately in checked source. The retained split/hstack graph exercises separate-output rows in its own study. [Packed lookup issue #280](https://github.com/vive-code-lang/vive/issues/280) · [Registered C controls](../board_marked/README.md) · [Retained-frame observer](../lut_root_marks/README.md)
