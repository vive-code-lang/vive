# AVI/OpenDML sparse-file allocation

`ffmpeg-avi-opendml-allocation` runs FFmpeg's registered AVI muxer with its original seekable AVIO sink, then runs the checked standalone AVI command and the integrated public command. Each muxer copies a 48,208-byte FFV1/PCM stream across its real 1 GiB OpenDML rollover. The receiver compares every byte of the 1,073,765,136-byte output and records `st_blocks * 512` for each file. The index has two RIFF segments, two masters, four leaves and 24 packets. [Original checker](../../../../ports/ffmpeg/avi/check.py) · [Registered sparse AVIO sink](../../../../ports/ffmpeg/avi/stock_oracle.c)

| Original allocation observation on M5 | Registered stock | Checked |
| --- | ---: | ---: |
| Standalone qualification | 16,846,848 B | 16,801,792 B |
| Integrated public command qualification | 106,496 B | 57,344 B |

The old standalone and public records agree on logical content and differ on physical allocation. Reopening both surviving output directories on the original M5 returned 106,496 and 57,344 allocated bytes for each pair. The replay keeps the recorded values, the later physical readbacks and fresh file observations separate. [Original standalone report](../../../../ports/ffmpeg/avi/macos-qualification.json) · [Original public comparison](../../../../ports/ffmpeg/avi/macos-public.json)

```sh
./benchmarks/bench study ffmpeg-avi-opendml-allocation
./benchmarks/bench study ffmpeg-avi-opendml-allocation -- --rewrite
./benchmarks/bench study ffmpeg-avi-opendml-allocation -- --full
```

The bounded run uses both checked commands. Each stock/checked pair writes new output names and then rewrites those same names. The two roles share a one-second wait. For each of the four pairs the receiver compares every logical byte in the union of both files' data extents. Bytes outside that union are holes in both files and read as zero. On this volume each comparison read 105,232 bytes per file and covered all 1,073,765,136 logical bytes. Filesystems without a usable hole map use the original complete byte-stream comparator. The checked probe observes all 24 packets, both streams and the index.

`--rewrite` adds unlink-and-recreate to each pair. `--full` adds both independent stock FFprobe scans, ordinary full-stream comparisons, the unlink control and the original seek, canonical-remux and streaming schedules, including nine seek targets and the complete 1 GiB pipe. `--work DIR` retains the sparse files in a new directory.

A cold run uses FFmpeg `239f2c733`, standalone AVI source `6026dac2b`, Core `07ba3363` for the standalone provider and the integrated command's `390be08d` application source. Core `fc5d5d530` reproduces all 21 generated AVI C units in the surviving integrated image. Issuing the same inputs with the compiler in the application's source checkout matched five units. The historical public-command record names the application revision and leaves its compiler unspecified. The registered central dispatcher and build recipe also reached public Git at `babc3a51a`. The retained integrated build script differs from that published copy by one blank line. The builder accepts an existing configured stock SDK with `--stock-build`, the pinned source tarball with `--archive`, and a Lean 4.19.0 executable with `--lake`. When a retained SDK has its commands and sparse AVIO executable, `--stock-oracle` can supply that executable directly. The original-products mode accepts the historical FFmpeg cache through `--original-cache`. [Build and source pins](prepare.py) · [M5 qualification](qualification-m5.json)

On the M5, both retained commands and both fresh source-built commands produced the lower pair on new names, the higher pair on rewrites and the lower pair again after unlinking. File reuse was sufficient to reproduce the historical difference with fixed inputs and arguments. The old reports do not record the prior state of those paths. A later observation in the fresh complete standalone schedule returned 57,344 checked bytes, while the corresponding public-command observation still returned 16,801,792 bytes. The readback preserves the phase of each measurement.

All twelve original, retained and freshly written logical files compared equal byte for byte. The source-host archive includes a lossless copy of the complete logical AVI. Both fresh commands passed the complete seek and pipe schedules, and all 210 generated C files in the integrated command matched its retained build. Three warm normal runs took 1.41, 1.42 and 1.42 seconds. The full control took 50.65 seconds. [Complete process observations](../../../results/2026-11-02-history/evidence/ffmpeg/avi-opendml)

The initial bounded implementation took 10.10 seconds. In a separate component profile the two independent stock FFprobe scans took 12.926 seconds, compared with 0.548 seconds for the ordinary full-stream comparisons. An immediate rewrite, a complete read, `fsync`, `F_FULLFSYNC` and a 0.3-second wait all left the lower allocation on this M5. Both one-second and 6.5-second waits produced the higher pair with the same inputs and writer arguments. The three final normal runs reproduced all four original extents. [Timing and file-history controls](qualification-m5.json)
