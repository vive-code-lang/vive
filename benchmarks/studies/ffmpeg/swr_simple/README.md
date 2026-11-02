# Registered sample-format silence fill

The original FFmpeg 8.1.1 process chose one of three implementations at startup. All three shared the same executable, link layout and command. The native arm restored FFmpeg’s 14 sample-format functions. The prior arm used the original checked adapter with its eight-byte fill loop. The selected arm used the same adapter and replaced two exports, `sample_paint` and `sample_initialize`. Its standard-library helper writes an exact eight-byte view as one word and uses a byte loop for other lengths.

The four complete commands pad packed and planar stereo U8, resample stereo S16 through planar S32 at 32 kHz and back to 48 kHz, or convert ten-channel S16 to planar F32 for packed output. Each arm first writes its full PCM result. The checks compare every byte with upstream FFmpeg and verify independent generated values for both padding paths and the ten-channel conversion. Separate traced commands count 14 actual registered API calls. The timer then launches FFmpeg with PCM sent to `/dev/null`. It records whole-process wall time, child CPU usage, switches, PID and final progress. The `output_us` field measures output media duration.

## Run

```sh
./benchmarks/bench study ffmpeg-swr-simple-fill-clock
./benchmarks/bench study ffmpeg-swr-simple-fill-clock -- --all --cpu 8 --output /tmp/swr.json
./benchmarks/bench study ffmpeg-swr-simple-fill-clock -- --compiler after --all --cpu 8
./benchmarks/bench study ffmpeg-swr-simple-fill-clock -- --archived-only
```

The Linux default runs all four 4,099-frame commands and the six three-arm launch orders. `--all` adds 262,147-frame inputs and repeats each order twice, yielding the original 288 children. `--frames`, `--case` and `--rounds` select a smaller cohort. `--check-only` runs complete output and registered-call checks. `--records` retains generated inputs and each child’s FFmpeg progress record.

A cold build uses an ordinary public Vive checkout, Lean 4.19, Clang, GCC, GNU binutils and FFmpeg’s SDL2/zlib development dependencies. The full FFmpeg SDK uses the original configuration. `--stock-build` accepts a prepared upstream SDK and `--native-c` accepts a matching issuer. The frozen `before` and `after` editions use their own Core compilers on the same historical sources. Unified Core omits the obsolete storage import.

## Measurements

The 288 original process records reproduce all eight cells’ per-arm medians and paired quartiles. On the large ten-channel conversion, prior/native was 1.046 and selected/native was 1.006. Two fresh historical-image cohorts on Xeon measured 1.033 and 1.037 for prior/native, then 1.000 and 1.004 for selected/native. All 576 timed children recorded zero busy ticks on their physical sibling. The large conversion issued 132 registered silence calls, and the large rate-conversion command issued 135. All 14 registered counts matched their original mask controls for each of the three arms in both commands. [Original children](inputs/original-samples.tsv.gz) · [Complete Linux qualifications and compiler comparisons](qualification-linux.json)

All 15 prior and two selected C units and objects, the checked archive and the FFmpeg adapter matched their original bytes. The rebuilt stock donor and diagnostic image matched the recorded extents of 28,210,920 and 28,226,968 bytes. The retained original diagnostic archive index gives its member name and extent. Whole-executable byte identity remains unverified. The source-host record also retains the preceding plain byte-loop experiment and the separate 144-child attribution cohort. The public clock measures the selected 67cd1a625 intervention. [Public input pins and original source paths](inputs/sources.json)

With the original issuer and upstream SDK prepared, the normal command rebuilt its registered product and ran in 2.12 seconds. It took 0.49 seconds with that product cached. The frozen before and after compilers each completed all 288 children and all 24 full-PCM comparisons. Their large ten-channel selected/native medians were 0.998 and 0.994.
