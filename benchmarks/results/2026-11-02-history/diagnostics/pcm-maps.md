# Registered PCM maps

Four PCM packet cases lost the element-counted loop after Core unification. On a Xeon Platinum 8573C, restoring those blocks in the post export recovered the pre compiler’s throughput in both paired cohorts. The 1,024-sample packet, public ABI, capture guard, ordinary fallback and complete-output checks were unchanged.

| Case | Post ns/packet, two seeds | Restored ns/packet, two seeds |
| --- | ---: | ---: |
| Signed 16-bit little-endian copy | 581.33 / 581.12 | 14.79 / 15.07 |
| Signed 16-bit byte swap | 302.05 / 302.20 | 18.87 / 18.24 |
| Unsigned 16-bit big-endian bias | 583.76 / 583.97 | 23.41 / 23.48 |
| Unsigned 32-bit big-endian bias | 589.03 / 590.20 | 42.89 / 42.86 |

The checked optimizer folds the first XOR with zero, the zero-distance input shift and the zero-distance output shift into register copies. The counted map planner compares the simplified graph with the earlier instruction forms and loses the loop. Clang 18 could not determine the number of iterations in the resulting multi-byte cursor loops. The restored version vectorizes 16 halfwords or eight words per vector. The one-byte bias loop still vectorizes 32 samples at a time in both products and takes 14.5 ns per packet. [Checked optimizer](https://github.com/vive-code-lang/vive/blob/c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd/core/Vive/Core/Optimize/Pipeline.lean) · [Body recognizer](https://github.com/vive-code-lang/vive/blob/c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd/core/Vive/Core/IdentityMap/Plan.lean) · [PCM maps](https://github.com/vive-code-lang/vive/blob/4d6d3a51776bf1dd6ceb1562a39873acda751c71/ports/ffmpeg/pcm/linear.vive)

The DAUD encoder and decoder use noncapturing maps with different input and output widths. Both compilers use byte cursors. Clang already recognizes their 16-step bit reversal, and substituting its intrinsic alone leaves the timings unchanged. An element-counted outer loop using the original checked mapper cuts encode from 3,981–3,990 to 250 ns and decode from 1,547–1,548 to 359 ns. Adding the intrinsic to that loop gives the same result. The two loops vectorize across 16 and 32 samples respectively. The captured-map restoration above has no effect on these cases. [DAUD procedures](https://github.com/vive-code-lang/vive/blob/4d6d3a51776bf1dd6ceb1562a39873acda751c71/ports/ffmpeg/pcm/special/samples.vive) · [Paired samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/pcm-map-samples.json.gz)

The extra checks covered 708 public packet histories, 840 arbitrary capture histories, seven overlapping-buffer refusals and all 65,536 sample words in each DAUD direction. All six Vive variants matched the independent expected bytes, result publication and destination guards. To rerun the native cases on an existing four-arm build, choose an allowed Linux CPU.

```sh
history=benchmarks/results/2026-11-02-history
python3 "$history/replay.py" pcm-linear-maps pcm-daud-maps --built "$built" \
  --out "$out" --cpu "$cpu" --cycles 2 --sample-ms 2 --seed 861108 --seed 975671
```

Use `--check-only` for the frozen workload’s complete output and refusal checks without timing.
