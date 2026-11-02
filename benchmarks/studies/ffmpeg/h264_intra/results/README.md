# Registered H.264 intra-prediction results

Core unification had little effect on complete H.264 decode time on the Xeon Platinum 8573C. Across 31 stream and predictor-stage combinations, the median post/pre time ratio was 1.000, with individual medians from 0.994 to 1.002. A second balanced run of 14 combinations spanned 0.995–1.002. The remaining cost depends on which predictor FFmpeg installs. [Paired times and guest profiles](observations.json.gz)

Each row uses one original stream and the matching registered FFmpeg decoder. The first ratio compares the historical Vive release with FFmpeg's normal assembly-enabled dispatch. The portable control replaces only the callbacks installed by that Vive release with the corresponding FFmpeg C functions. Split and joined use the same post-unification C, headers and Clang optimization level. In the joined build Clang can specialize the checked export inside its registered caller. Ratios are candidate time divided by control time, so lower is faster.

| Installed callbacks | Stream | Historical/stock | Post/pre | Post/portable C | Joined/split |
| ---: | --- | ---: | ---: | ---: | ---: |
| 7 | 16-frame intra16-8 | 1.048 | 0.999 | 1.030 | 0.986 |
| 19 | 16-frame intra16-8 | 1.130 | 1.001 | 1.112 | 0.921 |
| 30 | 16-frame intra16-8 | 1.197 | 1.000 | 1.175 | 0.891 |
| 42 | 48-frame High profile | 1.100 | 1.000 | 1.100 | 0.959 |
| 52 | 8-frame lossless 4:2:2 | 1.032 | 0.994 | 1.052 | 0.995 |

At 30 installed callbacks, specializing the checked functions removed 7,488 export calls per 16-frame playback. Registered instructions fell from 3,766,774 to 1,615,936. The complete decoder took 0.891× and 0.895× the split build's time in two runs and 1.063× and 1.065× stock time. The resident executable's machine text grew from 1,939,728 to 2,099,184 bytes. At 42 callbacks on High profile, specialization removed 17,112 export calls. Complete decode took 0.959× and 0.958× the split time and about 1.052× stock time. [Registered control and instruction counts](qualification.json) · [Registered caller specialization #262](https://github.com/vive-code-lang/vive/issues/262)

The lossless path behaved differently. On 4:2:2, the post-unification predictor took 1.052× and 1.051× the matched portable-C decoder time. Both ran 1,920 registered callbacks per playback. Portable C spent 302,714 inclusive instructions in those callbacks and checked C spent 2,505,516. Removing the checked export calls changed complete playback time to 0.995× and 1.001× the split build. The remaining work is in the predictor bodies, particularly the grouped coefficient adds. [Playback and callback records](observations.json.gz) · [Lossless coefficient reconstruction #263](https://github.com/vive-code-lang/vive/issues/263)

Ten companion kernel inputs run against Clang++ and Rust on both Xeon and Apple M5 Max. For example, checked 4×4 directions took 1.94–1.96× Clang++ and 1.44–1.46× Rust time on Xeon, while the 8×8 filtered-lossless input took 1.70–1.79× Clang++ and 1.91–1.96× Rust time. These are timings of the individual kernels. The complete registered decoder comparisons above use FFmpeg's stock or matched portable C controls. [Native case measurements](../../../../results/2026-11-02-history/measurements/paired.tsv.gz) · [Native predictor issue #122](https://github.com/vive-code-lang/vive/issues/122)

The original five studies recorded 996 resident intervals. Fresh builds decoded all 20 original films and matched 24,456,192 complete output bytes, 84 ordered callback histories and the original generated C and provider objects. The original direct guards also passed on 25 actual registered products, with 554,400 output comparisons and 440 untouched refusals. The normal public selectors rebuild the original Core issuer and FFmpeg into an empty cache. On this host that first run took 199.389 seconds. Each subsequent original selector took 0.706–4.948 seconds using the same cache. [Qualification and source revisions](qualification.json) · [Commands, scope and prerequisites](../README.md)
