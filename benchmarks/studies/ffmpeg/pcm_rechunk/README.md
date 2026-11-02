# Registered PCM rechunk filter

This study measures the complete FFmpeg process that streams PCM through the registered audio bitstream filter. The original checked provider owns packet splitting, partial-packet append, fractional timing and output cleanup. FFmpeg still allocates the packet shells, copies bytes and properties, and writes the output. The native `pcm-rechunk-*` cases time the checked packet decisions with Clang++ and Rust controls.

Build the upstream and checked products once from FFmpeg n8.1.1. The builder uses public revision `13fa45b5f` and the retained source patch to restore all 19 files used by the original provider and timing client at `b6e03663a`. It restores the original `c76fe1936` Core compiler through the shared packet-product source recipe. It checks the four production imports in the linked AVBSF object and records compiler preparation, FFmpeg build time, and the actual source revisions in `historical/pcm-rechunk/setup.json`. Use Lean 4.19.0 and Clang 18.1.3 to match the historical toolchain.

The source manifest lists the four provider imports recorded by the original Linux product. The builder verifies them in the linked filter object.

To inspect the recovered source first, run `python3 benchmarks/studies/ffmpeg/pcm_rechunk/prepare.py --cache /tmp/vive-rechunk --sources-only`. The manifest lists both Python entrypoints, the modules they import, the checked procedures and their dependencies, the C headers, the FFmpeg patch and the applicable notices. [Provider manifest](sources/provider.json) · [Source patch](sources/provider.patch) · [Compiler source recovery](../packet_products/recovery/revisions.json)

```sh
cache=/tmp/vive-ffmpeg
python3 benchmarks/studies/ffmpeg/pcm_rechunk/prepare.py \
  --cache "$cache" --archive /path/to/n8.1.1.tar.gz --cc /usr/bin/clang -j 16
./benchmarks/bench study ffmpeg-pcm-rechunk-command -- \
  --cache "$cache" --input /path/to/FATE/d-cinema/THX_Science_FLT_1920-partial.302
```

The first complete upstream D-Cinema packet is 36,004 bytes. The aligned command streams it through the DAUD demuxer and muxer. The other three commands use its stock-decoded six-channel, 96 kHz S16LE audio. The filter splits at 64 samples, appends until it has 4,096 samples, or alternates output sizes at 30,000/1,001 frames per second. Both products must emit every input byte in order. The timed commands deliver the output to the null device. After every timing sample finishes, the study reads back the aligned DAUD output and captures the raw filter output with the framecrc muxer. The per-arm traces preserve each packet's DTS, PTS, duration, size and CRC.

The default uses two packets for the small stream and 32 for the larger stream. Two alternating groups per workload launch 80 FFmpeg processes. Run a single workload with `--job large-split`, choose a Linux CPU with `--cpu`, and retain the fixture, full qualification outputs and sample pairs with `--artifacts`. The receiver uses Linux process affinity and reads sibling activity from `/proc/stat`. The primary metric is paired child CPU time. Elapsed process time and sibling CPU ticks are recorded separately.

```sh
./benchmarks/bench study ffmpeg-pcm-rechunk-command -- \
  --cache "$cache" --input /path/to/FATE/d-cinema/THX_Science_FLT_1920-partial.302 \
  --job large-split --rounds 12 --artifacts /tmp/vive-rechunk-split
./benchmarks/bench study ffmpeg-pcm-rechunk-command -- \
  --cache "$cache" --input /path/to/FATE/d-cinema/THX_Science_FLT_1920-partial.302 \
  --original --artifacts /tmp/vive-rechunk-full
```

The full replay uses the original 466-packet stream, 40 paired groups per workload and 1,600 timed processes. Each small group runs four consecutive commands per arm. Each large group runs one. The original 16.78 MB split took 1.036× the upstream CPU time. The other seven paired medians ranged from 0.994× to 1.003× upstream. [Historical measurements](history.json)

To compare compiler revisions, relink only the four generated Core exports against the historical FFmpeg objects. The provider source, C adapter, archive order and toolchain stay the same. The post-unification source drops the two obsolete builtin `import storage` declarations from the time and rational helpers, following the public frontend change. Supply prepared Core trees to skip compiling their tools.

```sh
python3 benchmarks/studies/ffmpeg/pcm_rechunk/reissue.py --cache "$cache" \
  --before-core /path/to/b5df8260c/core --after-core /path/to/c6014b6e7/core --cc /usr/bin/clang
./benchmarks/bench study ffmpeg-pcm-rechunk-command -- \
  --cache "$cache" --input /path/to/FATE/d-cinema/THX_Science_FLT_1920-partial.302 \
  --compare-unification --original --artifacts /tmp/vive-rechunk-compilers
```

On the qualification Xeon, the historical registered filter used 1.034× stock CPU for the large split, which emitted 21,847 packets. Its other seven full-scale paired medians ranged from 1.001× to 1.011× stock. All four generated provider objects, their archive and the stripped and unstripped FFmpeg executables were byte-identical before and after unification. The eight post/pre medians of 0.998× to 1.011× show the timing variation between identical programs. The compact receipt includes paired quartiles and absolute CPU times. [Linux qualification](qualification.json)

The original AVBSF client exercised allocation failures, retry/flush and held output references. Its MXF and GXF checks also verified real muxing and packet metadata. Those are separate correctness workloads. [Registered filter and correctness workload](../../../../ports/ffmpeg/bsf/pcm_rechunk/README.md)
