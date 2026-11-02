# Historical PCM compiler sources

The PCM and WavPack studies use the nativeC revisions listed below. Each snapshot contains the Lean modules imported by NativeMain, the declared Lake input `std/structural_keys.vive`, the matching C runtime and headers, and the original LICENSE and NOTICE.

| Issuer | Original Git revision | Scoped files |
| --- | --- | ---: |
| 67502b058 | `67502b0582e14c8f4125036549e55871c5a8fe30` | 149 |
| d60d09cc5 | `d60d09cc5f594648dc12471b5d66fba8262e7265` | 145 |
| 91294e762 | `91294e762537b23c9a7308f3ad3b02c3ef105f2d` | 145 |
| 75e05043a | `75e05043ae1f6fa651d66ffb7004554f4bd90529` | 145 |

From an ordinary Vive checkout containing public commit `fc01098a76a842292696867386f403ade86cc680`, materialize the snapshots outside the repository and build them with Lean 4.19.0.

```sh
python3 benchmarks/studies/ffmpeg/pcm_codecs/issuers/stage.py --repo . --output "$OUT/issuers"
for pin in 67502b058 d60d09cc5 91294e762 75e05043a; do
    (cd "$OUT/issuers/$pin/core" && lake build nativeC)
done
```

The executable is `$OUT/issuers/$pin/core/.lake/build/bin/nativeC`. Its C headers live in `$OUT/issuers/$pin/core/runtime`. To restore one issuer, append its short ID to the staging command.

The stage reuses the existing public F88 compiler recovery, then applies the original Git differences along the parent links in the inventory. The 91294e762 and 75e05043a snapshots both restore from d60d09cc5. The inventory lists every file copied into each issuer. A checkout with shallow history can supply the canonical commit archive instead.

```sh
gh api repos/vive-code-lang/vive/tarball/fc01098a76a842292696867386f403ade86cc680 > "$OUT/public-base.tar.gz"
python3 benchmarks/studies/ffmpeg/pcm_codecs/issuers/stage.py --public-archive "$OUT/public-base.tar.gz" --output "$OUT/issuers"
```

On Linux x86-64, Lake rebuilt and relinked the initial three nativeC executables from the archive-restored sources using the earlier publicly rebuilt F88 cache. Each compiler exported and ran the original signed PCM24 decoder and two biased PCM16 maps with its own runtime. The ordinary Git and GitHub archive routes produced the same 439 files across the three snapshots. [Qualification](qualification.json)

The historical five-codec comparison used 91294e762 for its intermediate lowering stage with codec source ca9e0f1fa. Lake rebuilt this compiler on Linux from the publicly reconstructed d60d09cc5 cache. It passed the same PCM24 and PCM16 exports and ran the original codec’s copy and swap paths with its own runtime. All 145 worker source files matched the public reconstruction. [Lowering-stage qualification](qualification-91294e762.json)
