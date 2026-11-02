# Compare registered audio before and after Core unification

The aptX, G.722, G.726, Nintendo 64 VADPCM and game ADPCM studies can issue the same checked provider with Core `b5df8260c` and `c6014b6e7`. Prepare the ordinary study with `--arm issuers`, then append `-issuers` to a job that runs the selected provider. For example, these commands compare G.722 trellis encoding in a preloaded FFmpeg context.

```sh
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build g722 \
  --arm issuers --cache /tmp/vive-ffmpeg --repo . --cc clang --jobs 8
./benchmarks/bench study ffmpeg-port-g722 -- --cache /tmp/vive-ffmpeg \
  --job official-encode-320-4-d1-resident-issuers --rounds 7 \
  --artifacts /tmp/vive-g722-issuer-pair
```

Each job compares five products. The reference uses the matching native FFmpeg provider. The historical checked product uses its recorded compiler. A second build compiles that historical provider at Clang `-O3`. The two unification products use the same checked source, source libraries and FFmpeg registration, with the runtime headers from their respective Core revisions. Preparation recompiles the adapter objects for every arm, including locally emitted aptX functions embedded in the FFmpeg translation unit. Each arm has to reproduce the full packet or PCM output before timing.

The post-unification frontend makes typed storage available directly. Preparation removes the old `import storage` directive from its private source copy. The two unification issuers also omit the older aptX exporter's unsupported private inline hint. Both keep its original list of procedures, root symbols and trusted foreign modules. Preparation records the applied changes in `issuer-comparison.json` under the study's cache directory.

| Study | Selected historical provider | Example job | Performance issue |
| --- | --- | --- | --- |
| aptX | Residual codec policy | `official-aptx-hd-decode-file-issuers` | [aptX and aptX HD decode time (#221)](https://github.com/vive-code-lang/vive/issues/221) |
| G.722 | Complete predictor and trellis | `official-encode-320-4-d1-dsp1-issuers` | [Encoder predictor and trellis costs (#222)](https://github.com/vive-code-lang/vive/issues/222) |
| G.726 | Stock-compatible provider | `official-sequence-g726-decode-resident-issuers` | [Predictor cost against native FFmpeg (#223)](https://github.com/vive-code-lang/vive/issues/223) |
| Nintendo 64 VADPCM | R40 decoder | `official-author-whole-instructions-issuers` | [Vector reconstruction cost (#225)](https://github.com/vive-code-lang/vive/issues/225) |
| Game ADPCM | Shared index decoder | `official-hvqm4-1-record-64-issuers` | [HVQM4 decode time (#224)](https://github.com/vive-code-lang/vive/issues/224) |

The `official` and `git` jobs use independently configured upstream source distributions. Marked instruction jobs exclude process startup. Resident jobs report the C client's in-process clock. aptX file jobs include the complete FFmpeg command. Each study's `results/issuer-pair.json` and compressed observations preserve those boundaries.
