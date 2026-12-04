# Registered QuickTime MACE decoders

Decode the four original FFmpeg FATE movies through the registered MACE3 and MACE6 decoders. Each command reads the complete mono or stereo QuickTime movie, resamples and writes raw signed 16-bit PCM to stdout. The runner verifies every output byte against the upstream FATE reference. Wall time includes process startup, decoding, resampling and delivery of stdout. A separate whole-process Callgrind run counts guest instructions. Each FFmpeg process runs on one CPU.

## Run

Use Linux with Clang, NASM, GNU Make, Git, util-linux and Valgrind. Install the Lean toolchain declared by each pinned Core revision, or supply matching built Core directories. Source preparation uses the public Vive Git history, the official FFmpeg 8.1.1 release archive and the independent upstream Git distribution. It downloads the four original QuickTime movies from the FFmpeg FATE server. Reuse existing downloads with `--release-archive`, `--git-archive` and `--samples`.

```sh
python3 -I benchmarks/studies/ffmpeg/mace/prepare.py --work /tmp/vive-mace
export VIVE_FFMPEG_MACE_PRODUCTS=/tmp/vive-mace/products
./benchmarks/bench study ffmpeg-mace-command
./benchmarks/bench study ffmpeg-mace-command -- --study official --case mac3-stereo --wall-only --blocks 2
./benchmarks/bench study ffmpeg-mace-command -- --full --ir-repeats 2 --report /tmp/mace.json --groups /tmp/mace.jsonl --artifacts /tmp/mace-profiles
```

Use `--check-only` to verify all complete decoded outputs. The default runs four alternating ABBA/BAAB blocks for each comparison and one whole-process instruction count per executable and movie. The full run uses the original 12-block timing design and executes each original SDK's public checks. These cover all four upstream FATE targets, file and pipe input, FFprobe packet and frame histories, retained frames and packet-error handling.

The official release uses the original external Vive archive. The upstream Git build embeds the checked code in FFmpeg's MACE translation unit. Each has its own upstream stock control and its own checked provider compiled by historical Core `b72858409`. The third comparison substitutes only the checked archive in the same official FFmpeg link, using pre-unification `b5df8260c` and post-unification `c6014b6e7`. Its source uses the same decoder procedures and trusted table access. The preparation step removes the retired storage profile import and places it at the older issuer's entry point. The four separate native packet benchmarks compare those Core issuers, Clang C++ and Rust on the final 97-byte packet with its carried state.

## Measurements

On an Intel Xeon Platinum 8573C, a clean build of all four original FFmpeg SDKs and both additional linked products took 28.94 seconds with both source archives, the FATE inputs and the three Core compiler binaries already available. All six products passed the complete-output check in 0.42 seconds. The default took 8.75 seconds. The full two-count replay took 23.10 seconds, and a second 12-block wall run took 9.08 seconds.

Across both 12-block runs the historical checked builds took 0.816–0.975 times the stock elapsed time. On the matched pair, post-unification took 0.996–1.003 times the pre-unification elapsed time. Whole-process guest instructions were 1.024–1.049 times stock and 0.9997–1.0001 times pre-unification. The separately symbolized stereo profiles place the increase inside the registered decoder callback. The embedded registered object measured 8,456 bytes in this reconstruction. The original recorded 8,320 bytes and slightly fewer whole-process instructions than stock on MACE6. Both records are retained. [Fresh results](results/xeon-8573c.json) · [Raw paired observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/mace/results/paired-wall.jsonl.gz) · [Original qualification](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/mace/qualification.json)

The archived combined media installation passed separate registration and functional checks. The historical process clock covered the dedicated official and Git builds. FFmpeg's public interface owns frame allocation and planar output. Vive owns channel admission, packet grouping, sample reconstruction and predictor state. The original decoder body and adapter retain their FFmpeg LGPL-2.1-or-later notices, including the MACE decoder attribution to Laszlo Torok and François Revol. FFmpeg's source archives include the applicable COPYING files. The FATE movies are fetched from their original URLs and are not stored in the repository. [Fixture URLs and data digests](study.json) · [Original checked port and notices](https://github.com/vive-code-lang/vive/tree/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/mace)
