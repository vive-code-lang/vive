# Stereo peak extraction on resampled PCM

The native cases use the exact 16-bit and 32-bit stereo output of the original 64-tap linear resampler. Each width has a 1,024-frame prefix, a 127-frame fragment, the complete 44,100 frames, a swapped misaligned plane layout and a 4,087-frame completed prefix before refusal. The input streams are shared with the full resampler study.

The table compares paired process clocks for four Clang C++ implementations on the same PCM, compiler flags and flat ABI. The fitted implementation computes the writable prefix before entering the sample loop. The guarded implementation checks both input and output extents per frame. The scalar builds disable loop and SLP vectorization. Each cell gives the ratio range from two independent seeds of 15 paired blocks.

| Host | Width and input | Guarded / fitted with vectorization | Fitted scalar / fitted vector | Guarded scalar / fitted scalar |
|---|---|---:|---:|---:|
| Apple M5 Max | s16-plain | 0.99–1.03× | 12.20–13.65× | 1.62–1.64× |
| Apple M5 Max | s16-short | 1.04–1.05× | 16.74–16.78× | 1.61–1.63× |
| Apple M5 Max | s32-plain | 9.56–9.60× | 5.87–5.91× | 1.63–1.63× |
| Apple M5 Max | s32-short | 9.45–9.46× | 5.83–6.41× | 1.61–1.62× |
| Xeon 8573C | s16-plain | 28.43–28.52× | 15.35–15.37× | 1.85–1.86× |
| Xeon 8573C | s16-short | 37.38–37.40× | 20.18–20.22× | 1.85–1.85× |
| Xeon 8573C | s32-plain | 16.73–16.74× | 9.02–9.03× | 1.86–1.86× |
| Xeon 8573C | s32-short | 20.81–20.84× | 11.22–11.23× | 1.85–1.85× |

On Xeon, moving checks out of the vector-enabled loop gives the largest improvement for both widths. Apple Clang still vectorizes the guarded 16-bit control effectively, while guarded 32-bit extraction is much slower than the fitted loop. The scalar controls isolate the overhead of testing extents on each frame. The compiler remarks in the raw reports distinguish vectorized loops from loops whose early memory-writing exits prevented vectorization. The intervention measures how the hand-written loop responds to those changes. A compiler change needs a separate run on the Vive export.

Run the four shipping arms with `./benchmarks/bench run "audio-stereo-peaks-*"`. After preparing and checking those cases, run `python3 -I benchmarks/studies/core/scoped_history/audio/controls.py --built BUILD --out OUT` for the five-arm experiment. [Native measurements](native-results.json.gz) · [Paired control samples and compiler remarks](control-results.json.gz).
