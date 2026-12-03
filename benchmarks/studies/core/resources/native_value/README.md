# Native value results at real callers

Choose the [CID reader](cid.py) to compare result conventions or generated Rust bindings. Choose the [AV1 callback](av1_value.py) to measure those conventions inside FFmpeg. Run the drivers from the repository root. The [measurement boundaries](#measurement-boundaries) distinguish decoder calls from full application commands.

These studies measure the checked CID decoder inside a Rust reader and the checked AV1 OBU header inside FFmpeg 8.1.1. Both callers consume the original application inputs. The elapsed timers and instruction markers surround the same work as their respective historical experiments.

| Historical ID | Measured work | Original inputs |
| --- | --- | --- |
| `core-cid-value-return` | The upstream Rust CID reader, seven checked out parameters and a returned result record | Two genuine CIDs, seven status inputs and a 31,088-row mixture |
| `core-cid-generated-value-binding` | Handwritten, generated, raw bindgen and installed Rust declarations with matched Clang O2/O3 objects | The same three reader histories |
| `ffmpeg-av1-value-return` | The registered FFmpeg OBU callback, packet/filter surfaces and file/pipe CLI paths | The R210 stream, five original FATE streams and five malformed controls |

## Run a selected experiment

The first run builds the pinned Lean 4.19 Core issuers from the public Git base and the retained changes in `history/`. The CID study uses the locked Cargo reader and Clang. Supply the Cargo executable from Rust 1.95.0 to reproduce the historical instruction counts. `--vendor DIR` accepts an offline Cargo vendor directory. Callgrind and the original CPU/sibling clock require Linux.

```sh
python3 benchmarks/studies/core/resources/native_value/cid.py value --events check --out /tmp/vive-cid
python3 benchmarks/studies/core/resources/native_value/cid.py value --events instructions --original \
  --built /tmp/vive-cid/build --out /tmp/vive-cid-counts
python3 benchmarks/studies/core/resources/native_value/cid.py binding --events time \
  --cargo "$(rustup which --toolchain 1.95.0 cargo)" --out /tmp/vive-cid-bindings
python3 benchmarks/studies/core/resources/native_value/av1_value.py --events instructions
```

Add `--before-core` and `--after-core` with built Core directories to include the frozen pre- and post-unification compilers. The CID value selector's `--pointer-control` runs the same value body through the original seven-output ABI, first with a separate call and then with that call inlined. It checks the complete reader output before measuring either variant.

The AV1 selector prepares independently configured release-tarball and Git-tag FFmpeg SDKs. Its DVD profiles build libdvdread 6.1.3 and libdvdnav 6.1.1 from source. Reuse a prepared build with `--sdk ORIGIN/PROFILE=DIR`, a dependency prefix with `--dvd-prefix` and the six original media files with `--media`. The FATE files have IVF contents under their original `.mp4` names. The default grades complete accepted and refused headers, registered file and pipe calls, and complete FFmpeg commands across the prepared SDKs. It times all eight historical and frozen cohorts and counts instructions for the official builtin R210 region. Add `--full` to count all four marked regions at bounded repetitions. `--original` restores the original input grid and clock denominators. `--events headers|registered|cli|instructions|time` isolates one receiver. The explicit `instructions` selection counts all four regions. For the original elapsed run, pin `--cpu` and park its actual SMT sibling.

## Measurement boundaries

The CID marked windows contain 4,096 genuine calls, 3,584 status calls and 31,088 mixed calls. The original elapsed windows contain 700,000, 630,000 and 497,408 calls. Input decoding occurs before each timer. The Rust reader checks both CID and error values.

FFmpeg demuxes the real AVPackets before starting the OBU timer. Each accepted sample records wall time, thread CPU time, sibling ticks and the complete packet/header counts and checksum. Registered filter qualification separately compares process status, diagnostics, packet properties, payload, side data and elementary-stream bytes. A changed native C header and the corresponding checked mutation must give the same changed outputs. The full CLI repeats file/stdin and file/stdout combinations.

The exact source and issuer revisions are in `pins.json`. The archived observations preserve the historical counter, artifact and clock boundaries. Fresh comparisons are in [the native ABI report](../../../../results/2026-11-02-history/native-value-abi.md).

The prepared Linux default completed in 3.319 seconds with both frozen issuers. The full bounded run took 8.054 seconds. Both graded 1,685 headers, 288 registered calls and 224 FFmpeg commands. The default retained six marked arms and all 24 admitted elapsed blocks. [Phase measurements](av1-default-qualification.json)
