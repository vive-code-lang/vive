# Combined FFmpeg release footprints

These studies measure the complete stripped Linux x86-64 executable. They cover seven Vive releases built against FFmpeg 8.1.1 at `239f2c733`. The registered tools are upstream `ffmpeg`, `ffprobe` and `ffplay`. The application study covers Vive’s standalone command, its registered-library and diagnostic builds, and the separate probe, MOV and VP8 programs included in each original release.

| Vive source | Registry fields | Minimum or correction fields | Application fields |
| --- | ---: | ---: | ---: |
| `e216a76f` | 0 | 0 | 5 |
| `00c1180d` | 24 | 0 | 2 |
| `9251e633` | 12 | 0 | 3 |
| `75e05043` | 18 | 12 | 4 |
| `5d8e9938` | 18 | 12 | 5 |
| `0dd68e59` | 18 | 12 | 5 |
| `c76fe193` | 0 | 12 | 0 |

Four saved inventory snapshots repeat 186 values from 60 of the 90 registry fields. The history receiver follows each inventory's source revision, profile, treatment, arm and program. A repeated inventory value contributes one reference to its original measurement.

## Run the three-tool check

The default reads the eighth release's restricted stock SDK. Preparing this SDK builds FFmpeg. The subsequent measurement reads three executable extents.

```sh
cache=/tmp/vive-ffmpeg-combined-releases
python3 benchmarks/studies/ffmpeg/combined_release_footprints/prepare.py \
  --cache "$cache" --release 0dd68e59 --profile checked --arm stock --jobs 8
./benchmarks/bench study ffmpeg-combined-release-registries \
  --cache "$cache" --verify-programs --sections
```

Use `--arm vive` in both commands to build and inspect the checked release. The original checked builder uses Lean 4.19.0. Pass `--lean-bin DIR` for an installed toolchain, or `--native-c FILE` for a prepared issuer of the selected revision. The original Linux programs use Ubuntu Clang 18.1.3, NASM 2.16.01, SDL2 and zlib. The `external` profile also needs the libvpx 1.14.0 headers and `libvpx.so.9`. The source builder accepts a prepared FFmpeg Git archive through `--archive FILE`.

The standalone application builders select their C compiler separately. The third release’s VP8 program uses Clang explicitly. The later `standalone-probe` and `standalone-mov` builders use the system `cc`, which was GNU C 13 on the qualification host.

A prepared SDK directory can be measured directly. Select its release, treatment and arm when using `--sdk DIR`. The output labels these as supplied images. `--verify-programs` runs the real version command on each upstream executable. `--sections` reports the ELF text, read-only data, data and BSS extents using GNU readelf. BSS occupies memory at execution.

## Select a release boundary

- `ffmpeg-combined-release-registries` covers the restricted software configuration, the full built-in software configuration and the restricted external libvpx configuration where available. The `00c1180d` registry also contains the original and minimum source-map treatments.
- `ffmpeg-combined-release-corrections` covers the AMR, channelmap, ISMV/RTP and FFplay showinfo configuration changes. Each selected correction retains its original upstream source and callback roles.
- `ffmpeg-combined-release-applications` measures the whole standalone or registered application selected with `--program`. Use `--profile application` when preparing these executables.

```sh
./benchmarks/bench study ffmpeg-combined-release-registries --history
./benchmarks/bench study ffmpeg-combined-release-corrections --history
./benchmarks/bench study ffmpeg-combined-release-applications --history
python3 benchmarks/studies/ffmpeg/combined_release_footprints/run.py all \
  --history --output /tmp/vive-combined-original.json
```

`--history` regrades the retained numbers without a compiler or an FFmpeg installation. `--all` measures all selected images physically and reports missing preparations. Use `--output FILE` to retain the individual comparisons. The result names the measurement boundary and reports the difference from each original file extent.

Each original release pinned its Core compiler, runtime, standard library and port sources together. The stock and checked arms within a profile are the relevant release comparison. Later checked releases also register the named `vp8_vive` decoder. The source and registration changes between releases matter when interpreting growth in the executable. See the [qualification](RESULTS.md) for the physical reissues and retained program comparisons.

