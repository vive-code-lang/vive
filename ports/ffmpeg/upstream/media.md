# Build and compare FFmpeg with Vive providers

Use this build to test a provider inside FFmpeg's registered codecs, filters, formats or tools. It produces a stock executable and a patched executable for each enabled program. Both start from the pinned FFmpeg 8.1.1 source and use the same compiler and profile. The patched build also includes the FFmpeg fixes listed in the build report. [Build driver](media_build.py) · [Individual integrations](README.md#integration-guides) · [Standalone commands](../README.md)

## Build and compare

Complete the [source and compiler setup](README.md#prepare-the-source-and-compiler) and install the zlib development headers. From the Vive root, choose a profile and a build directory. The `checked` profile configures the pipeline dependencies and the providers' native options. The `builtin` profile starts from FFmpeg's default built-in components. Both disable general library autodetection and use `pkg-config` for optional dependencies named by the providers.

```sh
profile=builtin
OUT=.research-cache/ffmpeg/vive-media-builtin
revision=$(git rev-parse HEAD)
python3 ports/ffmpeg/upstream/media_build.py --profile "$profile" --out "$OUT" \
  --vive-revision "$revision" --report "$OUT/build.json"
python3 ports/ffmpeg/upstream/media_check.py --stock-build "$OUT/stock" --vive-build "$OUT/vive" \
  --vive-revision "$revision" --driver-revision "$revision" --report "$OUT/media.json"
```

Each side contains `ffmpeg` and `ffprobe`. With SDL2 available, it also contains `ffplay`. Run the checker after the build succeeds and keep the sources and provider installation beside the binaries. It inspects the caller objects, relinks probes and uses `$OUT/link/provider-delivery.json`. For a later check with a different driver, supply the build revision to `--vive-revision` and the checker's revision to `--driver-revision`.

| To change the build | Builder option |
| --- | --- |
| Restrict enabled components | Set `profile=checked` and `OUT=.research-cache/ffmpeg/vive-media-suite` in the example. These are the builder defaults. |
| Build one side in an existing profile | `--mode stock` or `--mode vive`. The default is `both`. |
| Choose the player explicitly | `--ffplay --sdl-prefix PATH` for a particular SDL2 installation, or `--no-ffplay`. |
| Enable components covered by FFmpeg's GPL configure option | `--gpl` on the paired build. Review the [upstream licenses](licenses/) and [Vive license](../../../LICENSE) for distribution. |
| Set build inputs or parallelism | `--archive PATH`, `--native-c PATH`, `--cc COMPILER`, `-j JOBS`. |

## Read the reports

| Question | Report |
| --- | --- |
| Which programs and components did this configuration build? | `build.json` lists the programs, sizes, registration counts and provider imports. The builder compares names across enabled tools. The pair must include every stock name plus any explicitly declared additions. `additional_components` lists those additions. |
| Did the example files behave alike? | `media.json` records each pipeline in `cases`. The driver compares complete files where the encoding is fixed, decoded PCM or pixels from both readers, and packet timing. It tests the MPEG-4/AAC MP4 pipeline in the builtin profile. [Pipeline driver](media_check.py) |
| Did upstream regression targets pass? | Run the [FATE driver](fate/README.md) on the same pair. It records the configured targets, original verdicts and make exits. |
| Did a particular input reach a provider? | Use the component's call trace or refusal test. An import identifies a possible call site. A trace identifies calls during a run. [Integration guides](README.md#integration-guides) |
| How much upstream C does the product still compile? | Inspect the dependency inventory below, then compare preprocessed definitions. [Definition audit](../definition-audit.md#run-the-audit) |

If a patch fails to apply, start with its path in the builder's conflict report. The builder composes overlapping patches against the pristine source and regenerates shared files before compiling. Its `upstream_fixes` field identifies changes to the C implementation, including the image2 cleanup fix that closes files when probing or packet size validation fails. [Patch](img2dec-local-close.patch) · [Failure reproducer](../results/io/image2/)

## Inspect native source inputs

Use the same `OUT` as the build above. This compares each original C translation unit and the headers in its compiler dependency file to the pristine release.

```sh
python3 ports/ffmpeg/inventory_objects.py --stock "$OUT/src-stock" --source "$OUT/src-vive" \
  --build "$OUT/vive" --provider-root "$OUT/link" --provider-root ports/ffmpeg \
  --out "$OUT/objects.json"
```

Each row identifies upstream inputs, changed inputs or unknown inputs when the dependency file cannot identify the primary source. A caller with unchanged inputs can invoke a provider in another object. The [definition audit](../definition-audit.md) includes assembly and public declarations for its named configurations.

## Provider delivery

`--provider-delivery co-compiled` is the default. A provider can register its
`NativeLibrary` for an FFmpeg compilation unit through `Package.co_compiled`.
Clang then sees the checked procedures and their native callbacks together.
Other providers use their external archives. Use `--provider-delivery external`
to link independent groups through their archives. A checked projection of a C
record declared inside the caller shares that translation unit in either mode.

The build report keeps the actual external imports and co-compiled evidence
separate. The install records the source module and procedure for each local
export. Its FFmpeg object must depend on the installed adapter and the generated
checked header. A qualification compile uses the optimized build’s preprocessed input and
disables inlining so its private callable roots can be counted. The optimized object
shipped in FFmpeg keeps its usual flags. The receipt times external library
builds, local exports and per-object qualification separately. The delivery test runs external and
mixed builds, then substitutes a checked registry predicate while keeping the
original external archive installed. [Delivery qualification](tests/provider_delivery/check.py)

## Iterate on a configured provider

After editing the `url-registry` provider, use the same `OUT` and Core compiler as the paired build. This command refreshes the provider, invokes the configured FFmpeg Makefile to rebuild its callers, and compares the public operation with stock. [Provider registration](packages/protocol_registry.py) · [Consumer driver](consumer.py)

```sh
./dev consumer ffmpeg url-registry --build "$OUT/vive" --stock "$OUT/stock" --report "$OUT/registry.json"
```

The report names changed exports, caller objects, imported symbols and locally compiled roots. It records elapsed time for generation, rebuilding, inspection and the public comparison. Use `--link DIR` to select a configured provider installation. For a provider with a replay adapter, `--case DIR` runs saved input against both products. Re-run the paired pipeline check after making the focused change. [M5 and Xeon consumer measurements](../../../benchmarks/results/2026-11-17-public-consumers/README.md)

`archive_exports(..., generated_header=True)` composes the public header from
the compiler's C declarations. Use `incremental=True` with a custom header,
or pass `None` as the header and compose separate caller headers from the
generated declarations. In each source group, `names=None` selects every
public concrete procedure. Explicit names select a subset or map aliases.
The library's `.interface.json` identifies each export, its checked workers,
providers, generated files and source dependencies. Changes propagate through
those dependencies and the C compiler's depfiles. Generated products with
identical contents keep their timestamps. As with Make, use a fresh build if
a new file shadows a header earlier in the include search path.

## Recorded builds

The November 18 qualification at `451d9f652d` records three clean pairs, target-by-target software FATE results, focused codec reports, timings and remaining C bodies. Its reproduction section gives the host libraries and configuration flags. The earlier macOS releases below used smaller sets of providers. [Combined qualification](../checkpoints/2026-11-18/combined-988.md)

### Nine-library release at `c44f848`

The pipeline tests covered G.711, PCM24, FLAC, IMA, H.264, Y4M and QOI. The builtin pair also compared an MPEG-4/AAC MP4. [Original analysis](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/ports/ffmpeg/upstream/media.md#nine-library-release-at-c44f848) · [Builtin pipelines](../results/combined/builtin-macos-pipelines.json) · [Restricted pipelines](../results/combined/checked-macos-pipelines.json)

### Eleven-library release at `0c153df`

This build added zlib and PNG/APNG scanlines. The default FLAC encoders produced different files that decoded to identical PCM. [Original analysis](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/ports/ffmpeg/upstream/media.md#eleven-library-release-at-0c153df) · [Builtin pipelines](../results/combined/eleven/builtin-macos-pipelines.json) · [Restricted pipelines](../results/combined/eleven/checked-macos-pipelines.json)

### Twelve-library release at `e0ef85c`

The QTRLE test decoded MOV keyframes, deltas and duplicates to PNG. Refusing the checked entry suppressed output. [Original analysis](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/ports/ffmpeg/upstream/media.md#twelve-library-release-at-e0ef85c) · [Builtin pipelines](../results/combined/twelve/builtin-macos-pipelines.json) · [Restricted pipelines](../results/combined/twelve/checked-macos-pipelines.json)
