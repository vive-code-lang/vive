# Checked media inside FFmpeg

`media_build.py` builds stock and Surface-backed FFmpeg commands from the same pinned FFmpeg source with the same native compiler and component options. It builds `ffmpeg` and `ffprobe` on both sides and includes `ffplay` when SDL2 is available. The build report records each program, compares its registries and inspects the actual FFmpeg objects that call Surface. The port inventory records how much of each component runs in Surface. [Port inventory](../results/inventory.md)

From the repository root, build the Core compiler and fetch the pinned FFmpeg archive with `reference.py`. Then run the paired build and file comparisons. `--profile checked` selects the dependencies used by the acceptance suite. `--profile builtin` keeps FFmpeg’s default built-in software components, with external library autodetection off. Each profile has its own ignored output directory. Pass `--out` to choose a different one and `--mode stock` or `--mode vive` to build one side separately.

Use `--ffplay --sdl-prefix PATH` to build against a particular SDL2 installation. Add `--gpl` to exercise components FFmpeg puts behind its GPL configure option. `--mode prepare` applies the provider patches to the pinned source and reports source conflicts before building libraries.

Each provider has its own include directory. FFmpeg includes that provider's public header, which resolves private headers alongside their owner. `--out` contains a `link` shortcut to the most recent complete set of native libraries. The compiler and linker use the specific set built for their invocation.


```sh
(cd core && lake build nativeC)
python3 ports/ffmpeg/reference.py
python3 ports/ffmpeg/upstream/media_build.py --profile checked
python3 ports/ffmpeg/upstream/media_check.py
python3 ports/ffmpeg/upstream/media_build.py --profile builtin
python3 ports/ffmpeg/upstream/media_check.py \
  --stock-build .research-cache/ffmpeg/vive-media-builtin/stock \
  --vive-build .research-cache/ffmpeg/vive-media-builtin/vive
```

The builder merges the feature registrations against the upstream `configure` and applies the component patches in dependency order. It reconstructs shared source files from stock so an interrupted build can resume after a dependent patch changed the context of an earlier one. It checks the actual Vive imports in each listed FFmpeg object and requires matching public component names from `ffmpeg` and `ffprobe` across both builds. `--report PATH` writes a machine-readable build or acceptance receipt. The original license terms and upstream notices apply. [Upstream notices](licenses/) · [Vive license](../../../LICENSE)

The Vive-backed build also carries a local FFmpeg 8.1.1 fix for two numbered-image read failures. On an unsuccessful format probe or an excessive packet size, the image2 demuxer returns the original error through its existing cleanup path and closes the image files it opened. The stock control uses the original pinned source. [FFmpeg source patch](img2dec-local-close.patch) · [Reproducer and per-query descriptor counts](../results/io/image2/)

## Inspect native source inputs

Run the object inventory against the exact pristine release, patched sources, compiled objects, and installed provider include directories used for the product.

```sh
python3 ports/ffmpeg/inventory_objects.py --stock "$out/src-stock" --source "$out/src-vive" \
  --build "$out/vive" --provider-root "$out/link" --provider-root ports/ffmpeg \
  --out /tmp/vive-ffmpeg-objects.json
```

Each row names one original C translation unit in the build. The tool compares the source and headers listed by that object's compiler dependency file to their upstream versions. A provider header or changed source records a substitution. A local implementation with unchanged source can still call checked functions elsewhere. The inventory marks missing dependencies unknown. Assembly, platform objects and configurations excluded from this build need their own audit.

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

Build the compiler with `(cd core && lake build nativeC)`. From the repository
root, select an installed feature and its configured FFmpeg build.
Supply the stock build to run the feature's focused public comparison after the rebuild.

```sh
./dev consumer ffmpeg url-registry --build "$BUILD" --stock "$STOCK" --report /tmp/registry.json
```

The command finds the provider through the configured library search path. Use
`--link DIR` to select among multiple installations. It refreshes that provider,
then asks FFmpeg's own Makefile to update callers and relink the programs.
The report names changed checked exports, affected callers, actual imports and
co-compiled roots. Timings cover provider generation, the FFmpeg build, inspection
and the public comparison. For providers with a replay adapter, `--case DIR` runs
the saved input against the rebuilt candidate and stock. C probes track their
headers and the libraries actually opened by the linker. [M5 and Xeon measurements](../../../benchmarks/results/2026-11-17-public-consumers/README.md)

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

## Nine-library release at `c44f848`

| Pipeline | What is compared |
|---|---|
| FLAC → fixed-point volume → A-law and μ-law WAVE | Both WAVE files, independently modeled audio, packet timing, and CRC-damaged input |
| Packed S24BE in MOV → S32LE | Packed bytes, signed PCM samples and MOV packet timing |
| H.264 → YUV4MPEG2 → QOI | Three known YUV frames, their timestamps and first-frame RGBA pixels after the upstream color conversion |
| H.264 with coded residuals → YUV4MPEG2 | Four I/P pictures, 6,144 decoded YUV bytes and packet timestamps from both writers and readers |
| IMA WAV → fixed-point volume → FLAC | Both FLAC files, decoded PCM and timing |
| MPEG-4 video and AAC audio in MP4 | Builtin profile only. Whole file, decoded audio/pixels, packet times and reordered video packets |

Both profiles matched on seven complete files, and both readers decoded both writers’ files to the expected audio or pixels. The 32×32 H.264 residual stream produced one I and three P pictures. A private relink of the hybrid executable recorded 50 full transforms with nonzero AC coefficients and six DC-only transforms on that same decode-to-Y4M command. YUV-to-RGB color conversion, WAVE muxing and MOV multiplexing in the hybrid remain upstream. [Checked profile](../results/combined/checked-macos-pipelines.json)

The builtin stock and hybrid executables both registered 480 decoders, 169 encoders, 359 demuxers, 181 muxers and 443 filters, with matching names. They produced an eighth byte-identical file, a 54,708-byte MP4 combining upstream MPEG-4 Part 2 video and AAC audio. Both readers agreed on all 60 packet timestamps, including five reordered video packets, and reproduced 55,296 YUV bytes and 192,512 PCM bytes. [Builtin profile](../results/combined/builtin-macos-pipelines.json)

These macOS arm64 binaries use Vive `c44f848` and the acceptance driver at `739af72`. Each hybrid imports 27 distinct Vive functions from ten FFmpeg objects. Neither stock executable imports one. The builtin `ffmpeg` grew from 21,753,064 to 21,837,352 bytes. The small-profile executable grew from 5,476,168 to 5,543,896 bytes. These are executable file sizes with this compiler and configuration. [Builtin build](../results/combined/builtin-macos-build.json) · [Checked build](../results/combined/checked-macos-build.json)

## Eleven-library release at `0c153df`

Both profiles now enable zlib and include the registered PNG/APNG scanline decoders, default PCM16 FLAC encoder and selected H.264 packed-store transform. The complete component lists matched between stock and hybrid. The builtin pair each registered 502 decoders, 176 encoders, 359 demuxers, 181 muxers and 443 filters. Its executable grew from 21,954,936 bytes to 22,055,912 bytes. The checked pair registered 14 decoders, 12 encoders, 16 demuxers, 16 muxers and 21 filters. Its executable grew from 5,527,560 bytes to 5,612,008 bytes. Each hybrid imported 30 distinct Vive functions across 12 FFmpeg objects. Comparing binary sizes across the two releases would also measure the addition of zlib. [Builtin build](../results/combined/eleven/builtin-macos-build.json) · [Checked build](../results/combined/eleven/checked-macos-build.json)

The regular PNG, Adam7 PNG and two-frame Adam7 APNG fixtures produced four byte-identical QOI frames from both writers. Both readers recovered independently computed pixels. The instrumented pipeline counted 11 ordinary rows, 22 interlaced rows and 37 interlaced animation rows. The default FLAC encode used fixed-point volume on 2,069 stereo samples. The stock file was 10,881 bytes and the Vive file was 11,145 bytes. Both readers decoded both versions to the same 8,276 PCM bytes. Their stream MD5 and five packet durations matched. The explicit level-5 encoder control still produced identical files. The separate multiplexed MPEG-4/AAC file also passed on the builtin configuration. The driver at `6016674` reran each profile independently. [Builtin pipelines](../results/combined/eleven/builtin-macos-pipelines.json) · [Checked pipelines](../results/combined/eleven/checked-macos-pipelines.json)

## Twelve-library release at `e0ef85c`

The Core compiler, checked sources and acceptance driver all came from the same Git archive. Both configurations include the selected packed PNG scanlines, the selected FLAC encoder and the RGB24 QuickTime Animation decoder. The builtin stock and hybrid registered identical names for 502 decoders, 176 encoders, 359 demuxers, 181 muxers and 443 filters. Their executables were 21,954,936 and 22,055,992 bytes. The restricted pair registered 15 decoders, 13 encoders, 16 demuxers, 16 muxers and 21 filters. Each hybrid imported 31 distinct Vive functions across 13 FFmpeg objects. The stock controls imported zero. [Builtin build](../results/combined/twelve/builtin-macos-build.json) · [Restricted build](../results/combined/twelve/checked-macos-build.json)

Both MOV-to-PNG pipelines decoded three keyframes, seven partial-line deltas and three duplicates. Both PNG writers produced the same 4,213 bytes over the thirteen files, and both readers recovered the expected 15,873 RGB bytes. Replacing the checked QTRLE entry with a refusing function caused FFmpeg to emit no frame. The earlier H.264, PNG/APNG, PCM24, volume and FLAC cases were rerun. Both readers reproduced all 8,276 PCM bytes from each default FLAC file. The builtin pair also reproduced the 54,708-byte MPEG-4/AAC MP4 using upstream codecs. [Builtin pipelines](../results/combined/twelve/builtin-macos-pipelines.json) · [Restricted pipelines](../results/combined/twelve/checked-macos-pipelines.json)

The standalone command built from the same archive produced a 42-byte FLAC header before receiving any PCM, then emitted a complete 11,482-byte stereo frame after 4,096 samples and before input EOF. FFmpeg and Xiph libFLAC independently decoded six streams. The ASan/UBSan build repeated the streams and ten refusal paths. [Standalone file and pipe results](../results/combined/twelve/standalone-flac-macos.json)

Use `--profile` to select provider coverage and `--mode` to select stock or Vive. These choices are independent: a checked profile is not itself proof that the resulting binary used Vive providers.
