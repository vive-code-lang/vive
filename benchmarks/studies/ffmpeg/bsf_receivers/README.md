# Registered FFmpeg bitstream-filter receives

Each marked interval contains 32 calls to `av_bsf_receive_packet` on one of the original packets. The clients check the full returned bytes, release and retention behavior outside the measured region. Separate installed stock and checked FFmpeg products consume the 150,000-byte padded D-10 packet and the ordinary 5,986-byte interframe packet. The original chomp word-only, quick-exit and selected loop providers remain distinct.

The IMX provider study also compares the direct procedure with the R36 source-composed implementation. Both genuine R36 generated units reproduce their original C bytes. On the padded packet, the providers add 191 and 207 guest instructions per receive over stock.

The IMX linkage experiments recompile the filter, dispatcher and checked providers. One links their ordinary separate objects. Two use target-local LLVM IR with the default or 500 inline threshold. The original official release also tests thin and full LTO on these target members. The remaining FFmpeg static libraries keep the SDK configuration. These studies record instructions per receive. The separate `ffmpeg-command-chomp` and `ffmpeg-command-imx` studies run complete file and pipe commands.

Use Linux, Lean 4.19, Clang and LLVM 18, GNU gold with its LLVM LTO plugin, and Valgrind. Supply static FFmpeg 8.1.1 SDKs for its Git and official source distributions, or use the shared FFmpeg source cache. Each SDK must contain its build configuration, libraries and normal FFmpeg link recipe.

```sh
export VIVE_BSF_HISTORY_CACHE=/tmp/vive-bsf-history
python3 benchmarks/studies/ffmpeg/bsf_receivers/build.py prepare \
  --cache "$VIVE_BSF_HISTORY_CACHE" --git-sdk /path/to/git-sdk \
  --official-sdk /path/to/official-sdk
./benchmarks/bench study ffmpeg-bsf-chomp-marked-receive
./benchmarks/bench study ffmpeg-bsf-imx-local-linkage
./benchmarks/bench study ffmpeg-bsf-imx-provider-composition
./benchmarks/bench study ffmpeg-bsf-imx-linker-profiles
./benchmarks/bench study ffmpeg-bsf-chomp-marked-receive -- --all --workers 4
```

The quick commands select one original packet and the matched providers. `--all` runs each original repeat and both packet shapes. `--origin`, `--packet`, `--provider` and `--layout` narrow the result further. [Original marked fields](originals.json.gz) · [Standalone byte scan](../../stdlib/byte_suffix/)
