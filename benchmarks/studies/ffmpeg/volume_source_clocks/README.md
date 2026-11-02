# Registered FFmpeg fixed-volume source clocks

These four studies time the original FFmpeg 8.1.1 resident `abuffer → volume → abuffersink` graph. Each child constructs its graph and stereo S16 inputs, runs a warm pass, then clocks four complete send/receive passes. The client checks format, channel layout, sample rate, frame size, PTS and duration. Outside the clock, the receiver compares every output byte with an independent signed PCM oracle, checks frame ownership and counts the actual checked plane calls. Packed frames call one plane per packet. Planar stereo calls two.

| Selector | Original paired cells | Original children |
| --- | ---: | ---: |
| `ffmpeg-volume-loop-source-clock` | 8 explicit-loop Q384 | 192 |
| `ffmpeg-volume-map-source-clock` | 8 first-map Q384 | 192 |
| `ffmpeg-volume-signed-source-clock` | 16 canonical signed Q384/Q65536 | 384 |
| `ffmpeg-volume-gain-copy-clocks` | 96 additional source/gain cells, 32 carried forward | 2,304 additional, 3,072 combined |

The combined table has 128 distinct cells. Its 16 source/gain treatments vary signed arithmetic, load/store spelling and how the adapter handles a shared output. Eight geometries cover packed and planar stereo, 160 and 4,096 samples per frame, and writable and retained inputs. The full schedule uses 327,680 stereo frames per pass and 12 balanced paired blocks. It preserves the original child order. The displayed throughput is the median of each child’s scalar samples divided by its own duration. The paired ratio and quartiles use the two elapsed times from each block. [Original treatment catalogue](../../../../ports/ffmpeg/results/mac-volume-controls/cases.json) · [Original client](../../../../ports/ffmpeg/upstream/volume_api.c)

The ordinary commands build the original stock configuration and cache the registered programs. A prepared SDK can be supplied with `--stock-build`. A cold build requires the FFmpeg 8.1.1 Git archive or `--ffmpeg-source`, a C compiler and the platform’s FFmpeg build tools. The M5 stock SDK build took 31.23 s. Prepared defaults took 0.29–0.53 s on the M5 and 0.19–0.23 s on a Xeon Platinum 8573C with Clang 18.1.3. They use 20,480 stereo frames, two frame geometries and two paired blocks. The gain/copy default compares two source treatments. Use `--all` for the original schedule, `--check-only` for full PCM and dispatch checks, and `--archived-only` to regrade the historical raw tables without compiling.

```sh
./benchmarks/bench study ffmpeg-volume-loop-source-clock
./benchmarks/bench study ffmpeg-volume-map-source-clock
./benchmarks/bench study ffmpeg-volume-signed-source-clock -- --all
./benchmarks/bench study ffmpeg-volume-gain-copy-clocks -- --all --output /tmp/volume-cells.json
```

The normal source build compiles the eleven distinct C bodies retained from ten original provider archives. It links the registered filter into the stock SDK. On the M5, all thirteen original units had identical machine text after recompilation. The three archived disjoint adapter objects were identical, and their 4,948-byte machine text also matched the rebuilt adapter. The original Mac used macOS 26.7.1 and Apple Clang 21.0.0 (2100.3.34.2). The reissue used macOS 26.7.2 and Apple Clang 21.0.0 (2100.4.1.1). Complete object bytes differed. The relinked stock resident program was 581,464 bytes, compared with 581,472 in the original record. `--held-products` links the original Apple provider archives and surviving disjoint adapter objects when their SDK directories are available. [Provider inventory](inputs/providers.json) · [Machine-text and clock qualification](qualification-macos.json) · [7,440 fresh Mac child timings](samples-macos.json.gz) · [Linux source-build qualification](qualification-linux.json)

The historical map emitter generated its own loop and bypassed the checked map body. Core corrected that path at `fc13a806`. The separate `--frozen before|after` treatment issues the retained explicit, unsigned mapped, canonical signed or named disjoint Vive source with the corresponding frozen compiler. The post compiler uses the source without its retired `import storage` declaration. The three canonical provider objects and their complete registered executables were byte-identical under the two frozen compilers. The existing `ffmpeg-resident-volume` study measures the explicit Q384 graph under those compilers on Linux. [Original implementation correction](../../../../ports/ffmpeg/results/mac-volume-controls/README.md) · [Resident Linux receiver](../audio_dispatch/README.md)

On writable 4,096-sample packed frames at Q384, the historical canonical signed provider took 0.521× stock time. The held and source-reissued providers took 0.533× and 0.516×, while the same Vive procedure under the two frozen compilers took 1.779× and 1.807×. Applying the published signed-word row to the post compiler’s actual registered provider changed the two packed Q384/Q65536 ratios from 1.807/1.499 to 0.820/0.690. The corresponding 160-sample shared planar ratios improved from 1.549/1.417 to 1.354/1.160. The controlled row passed all 65,536 signed input values at each of 17 gains, three refused inputs and all 96 registered child clocks. [Signed-Q8 issue #112](https://github.com/vive-code-lang/vive/issues/112) · [Checked word-access control](../../../results/2026-11-02-history/variants/audio_volume/word-word.patch)

```sh
./benchmarks/bench study ffmpeg-volume-signed-source-clock -- \
  --all --frozen after --word-row --shape s16-4096-0 --shape s16p-160-1
```
