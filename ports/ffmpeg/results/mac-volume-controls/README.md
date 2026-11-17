# Fixed PCM16 volume in FFmpeg

Implementation correction: historical `map` results here used a compiler-generated C loop that bypassed the checked map body. Core `fc13a806` removes that path and compiles the ordinary checked source. The recorded measurements and source-token counts retain their named revisions; they do not establish current-source performance or completion of the native-Vive migration. [Current native boundary](../../../../core/runtime/README.md)

The benchmark sends fresh stereo AVFrames through one `abuffer → volume → abuffersink` graph in FFmpeg 8.1.1, pinned at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Stock and Vive use the same driver, input bytes and graph options. The producer receives one S16 plane and one integer gain in units of 1/256. A gain of 384 scales by 1.5. A gain of 65,536 exercises the first value for which FFmpeg switches to its wider product.

The selected fast path handles fixed precision S16 and planar S16 when ReplayGain is set to `drop`. FFmpeg evaluates expressions and retains frame properties, unity and silence handling, other sample formats, and its `ignore`, `track` and `album` ReplayGain modes. At extreme gains its signed clip takes a 32-bit argument. For example, multiplying −32,768 by Q8 gain 16,777,217 produces a negative rounded result below the signed 32-bit range. Narrowing it before clipping produces +32,767, which the exhaustive comparison checks.

## Reading the data

`shared=0` transfers a uniquely owned frame to FFmpeg. `shared=1` retains a reference to that input and requires a distinct output frame. The correctness gate checks buffer identity, sample order, packed/planar format, channel layout, sample rate, PTS, duration, time base and frame metadata. Graph construction, corpus preparation, one warm pass, file I/O, and the final drain are outside the timer. Each timed pass includes AVFilter send/receive operations and their actual allocations and reference releases.

Each workload has 12 paired blocks on one Apple M5 Max. Every process handles 327,680 stereo frames per pass for four timed passes. Paired order is balanced within each case, and case order is shuffled with seed 811. Smaller `paired_vive_over_stock_ns` is faster. Throughputs are independent median scalar samples per second for each implementation. The median of the paired time ratios need not equal a ratio of the two throughput medians.

The catalogue identifies the raw file for every cohort. The combined summary includes the original explicit byte loop, the first checked map, and the signed map. Experimental raw data are in this directory. The primary implementations retain their own raw files. [Case catalogue](cases.json) · [All summaries](summary.tsv) · [Experimental timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/mac-volume-controls/timings.tsv) · [Original](../mac-volume-original/) · [First map](../mac-volume-map/) · [Signed map](../mac-volume-signed/)

The unsigned map uses the scalar signed-bit arithmetic in `20ea3c0`. The signed map uses `sext` and fixed-width `sar`. The centered control computes an unsigned biased product for Q8 gains below 65,536 and retains the same wide-gain formula above that threshold. The `fortified` emitter spells the fixed-size transfer `memcpy(...)`, allowing the Apple SDK macro. The `ISO` emitter spells it `(memcpy)(...)`. In both controls the native renderer emitted the bounds check and loop, then passed each sample and the captured Q8 gain to the checked scalar. The production adapter copies a distinct FFmpeg plane before calling the in-place map. The `disjoint` control instead used the renderer’s two-view loop to read that input directly. [Centered control source](centered.vive) · [Disjoint control builder](https://github.com/vive-code-lang/vive/blob/3c0ac535753704548c48a762960a8cd746e38f91/ports/ffmpeg/upstream/volume_control.py)

At Q8=384 on 4,096-sample shared frames, the first map delivered 1.695 Gsamples/s packed and 1.681 Gsamples/s planar. Skipping the preliminary copy with the same scalar gave 1.710 and 1.690 Gsamples/s. Changing signed arithmetic and fixed-size transfers had the larger effect. The signed ISO control delivered 3.337 and 3.142 Gsamples/s with the original adapter, and 3.904 and 3.721 Gsamples/s with the disjoint adapter. The corresponding stock medians in the latter cohort were 7.710 and 7.292 Gsamples/s. The simpler adapter remains the production path.

The separately configured release repeated the two gain cohorts after the complete signed filter passed FFmpeg FATE and the checked reference on all 17 signed-input domains. For Q8=384 and 4,096 samples per plane, writable packed and planar frames reached 4.779 and 4.665 Gsamples/s in Vive, versus 2.485 and 2.457 in stock. Their median paired time ratios were 0.521 and 0.525. Shared frames reached 3.703 and 3.648 Gsamples/s in Vive, versus 8.257 and 7.825 in stock, with ratios of 2.233 and 2.161. At Q8=65,536 the writable ratios were 0.961 and 0.955, and the shared ratios were 2.320 and 2.286. [Release summary](../mac-volume-signed/summary.tsv) · [Release correctness](../mac-volume-signed/correctness.json)

## Reproducing a cohort

Use the repository’s pinned Lean toolchain and a C compiler. Build `nativeC` from `core`, save the chosen checked producer from Git, and pass both explicitly to the upstream builder. The original loop is in `adb1d5de43078e714498d20a03d00cf4151dbfae`. The first map is in `20ea3c0f0de6dcbbef9d59783f8d16520565b515`. Use the signed producer from the same revision as the release results. Its metadata records the compiler revision.

```sh
cache=.research-cache/ffmpeg
native="$PWD/core/.lake/build/bin/nativeC"
source="$PWD/ports/ffmpeg/volume.vive"
build="$cache/volume-reproduction"
python3 ports/ffmpeg/upstream/volume_build.py --out "$build" --mode both \
  --native-c "$native" --volume-source "$source"
python3 ports/ffmpeg/volume_check.py --builds "$build" --volume-source "$source" \
  --lake lake --out "$cache/volume-check"
for gain in 384 65536; do
  python3 ports/ffmpeg/volume_check.py --builds "$build" --bench --gain-q8 "$gain" \
    --out "$cache/volume-bench-$gain"
done
```

To run the upstream `fate-filter-volume` case, build a separate stock/hybrid pair with `--fate`, then pass its directory to `volume_check.py --fate-builds`. To compare candidates against exactly the same stock archive, link `stock` and `src-stock` in each fresh build directory to their counterparts in the original build, then use `--mode vive`.

For the matched fortified control, build a second compiler in an isolated copy of the signed compiler source. In `core/Vive/Values/Native.lean` and `core/Vive/Values/CByteMap.lean`, replace the generated-C string `(memcpy)(` with `memcpy(` and rebuild `nativeC`. Pass that compiler to the same producer builder. This changes only the spelling of the fixed-size transfers at code generation. On this host, recompiling the first unsigned map with the signed-capable fortified compiler produced a byte-identical native object to the initial map benchmark.

For the disjoint signed control, build the second path with the same compiler and source, then pass the new directory to the usual benchmark. Use `--mapper volume_sample` with no `--wide-mapper` for the first unsigned map. For `centered.vive`, use `--mapper volume_small_sample --wide-mapper volume_sample`.

```sh
# Run from the experimental checkout recorded above.
python3 ports/ffmpeg/upstream/volume_control.py --stock-builds "$build" \
  --out "$cache/volume-disjoint-reproduction" --native-c "$native" \
  --volume-source "$source" --mapper scale_small --wide-mapper scale_wide
```
