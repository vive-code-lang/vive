# Registered raw PCM FFprobe process clocks

Each study starts the original FFprobe command on 44.1 kHz stereo signed 16-bit little-endian PCM, captures its complete packet CSV and measures the child through exit. A 64 KiB stream yields four packets. A 16 MiB stream yields 1,024. The independent output check verifies the position, size, duration and both timestamps for every packet. [Original operator](original_bench.py) · [Original 192 timed processes](original.json)

| Selector | Checked source | Registered product |
| --- | --- | --- |
| `ffmpeg-command-raw-pcm-size` | `05a93b2fd` | Packet-size and seek decisions in the raw PCM format object |
| `ffmpeg-command-raw-pcm-read` | `2cf9a6888` | Packet read and publication, raw-header admission and the checked AIFF reader in the later FFprobe product |

Both editions build their own stock and checked FFprobe from FFmpeg `239f2c733`, with the historical Core `e216a76f8` compiler and runtime. The original sources are staged from public Git plus the edition-specific changes. A cold build needs the pinned Lean toolchain, Clang, NASM and GNU make. A prepared compiler can be supplied with `--core` and the pinned FFmpeg tarball with `--archive`. [Sources and configuration](sources.json) · [Builder](prepare.py)

```sh
./benchmarks/bench study ffmpeg-command-raw-pcm-size -- --cpu 94
./benchmarks/bench study ffmpeg-command-raw-pcm-read -- --full --cpu 94
./benchmarks/bench study ffmpeg-command-raw-pcm-read -- --callbacks --cpu 94
```

The bounded command uses the original three warmup pairs and two scored pairs per input. `--full` restores all 24 scored pairs. Each treatment runs to completion in its own process, including startup, AVIO, packet CSV formatting and capture. The optional GDB qualification counts registered calls on the short input before the timing run. The size edition called its checked size provider five times. The read edition called its checked raw header once and its checked packet reader five times, including the terminal read.

Both fresh full rotations matched every packet on all four products, with no busy ticks on the parked sibling. Across those two rotations, the checked/stock median ratios ranged from 0.985 to 1.011. The original read edition recorded 0.949 on the long input. [Fresh qualification](qualification.json) · [Complete outputs and individual process durations](../../../results/2026-11-02-history/evidence/ffmpeg/raw-pcm-format)
