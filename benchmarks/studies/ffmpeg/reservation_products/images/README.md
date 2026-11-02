# Registered SGI, Sun Raster, Targa and XWD image codecs

These studies build FFmpeg 8.1.1 with the original registered Vive callbacks and the independently repaired C callbacks. The XWD foundation also builds untouched FFmpeg. Each resident clock starts after codec initialization and an untimed call. Complete-program clocks include launching FFmpeg, delivering its input, processing the frames and consuming its output. The Linux runner records those clocks separately from `wait4` child CPU and process wall time.

| Study | Resident clock | Complete FFmpeg command |
| --- | --- | --- |
| `ffmpeg-port-sgi` | 18 encode or decode calls, flat and noisy 259×129 gray and RGBA64LE, plus two FATE decodes | Six original RLE files, one transcode per process, through files and stdin |
| `ffmpeg-port-sunrast` | 24 calls, flat and noisy 320×180 gray and BGR, plus seven FATE decodes | Seven original files, one transcode per process, through files and stdin |
| `ffmpeg-port-targa` | 24 calls, the same four synthetic images, plus CTC16, CTC24 and UTC24 decodes | Five compressed FATE images, one transcode per process, through files and stdin |
| `ffmpeg-port-xwd` | 512 indexed or 256 direct encode/decode calls on 319×187 X.org captures | 16 original XWD frames decoded or transcoded from a file stream or stdin. Every rebuilt arm uses the same complete-program relink. |
| `ffmpeg-port-sgi-repeat` | Four checked row implementations at identical linked text addresses, 400 calls per synthetic packet and 128 per FATE packet | The separately installed selected codec also runs the original SGI resident and six-image process cohorts. |
| `ffmpeg-port-sunrast-literals` | Four encoder descriptors in one executable, 64 frames per arm, including exact 257×5 escape and run cases. The three normal decoders also process 32 frames per FATE input. | The separately installed selected codec runs the original Sun Raster cohorts. |
| `ffmpeg-port-targa-bulk` | Four decoder descriptors in one executable, 96 frames per arm | The four complete programs decode 32 copies of the original UTC24 into frame CRCs. The separately installed selected codec also runs the original Targa cohorts. |
| `ffmpeg-port-xwd-tight` | Four descriptors rotate through 16 groups in each process. The default uses 48 calls per descriptor and group, across eight original X.org captures. | Six codec implementations share one FFmpeg parser and all other code. Each command consumes 16 numbered, file-streamed or stdin frames. The three separately installed products run those same commands. |

## Build and run

Use a Linux FFmpeg build environment with Lean 4.19.0, Clang 18, GNU binutils, make, nasm and pkg-config. Set `ARCHIVE` to an FFmpeg 8.1.1 source archive. The Git release used commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Each variant study builds its own original foundation when the required products are absent.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build sgi-repeat \
    --repo . --cache "$CACHE" --archive "$ARCHIVE" --cc clang-18 --jobs 6
./benchmarks/bench study ffmpeg-port-sgi-repeat --cache "$CACHE" --rounds 4 \
    --artifacts "$OUT"
```

`--input media=DIR` uses a local directory containing the original FATE filenames. Otherwise the builder fetches them from the URLs recorded in each foundation's `study.json`. The XWD studies unpack the original project-generated X.org captures and independent active-pixel observations. The X11 producer is retained in `xwd/x11.c` and `xwd/x11.py`. `--input resident-counts=benchmarks/studies/ffmpeg/reservation_products/images/xwd-tight/original-counts.json` restores all original XWD registered call counts.

The recovered port and compiler revisions are recorded separately in each manifest. By default the builder stages the original Core Lean sources from a public Git base and a source patch, runs `lake build nativeC`, and exports the checked C and headers from the staged Vive sources. Use `--tool lake=/path/to/lake` for a separate Lean 4.19.0 toolchain or `--tool exporter=/path/to/nativeC` for an already built historical issuer. SGI/Targa used `51cc2bed86a2f47908636470682629cc1a4f073f`. Sun Raster/XWD used `29176212064cd86d664c2aeecfbbbe8a110623db`. The follow-on `changes/` directories retain the source differences for each linked control. The emitter, providers, FFmpeg and complete products are built outside the checkout.


## Archived and fresh observations

The clean public build qualified 189 jobs and reproduced all 365 archived C/header units byte for byte. The four foundation studies also matched every complete qualified output against both original FFmpeg distributions, covering 120 comparisons and 89,076,510 bytes per distribution. The full-count XWD control restores 768–4,096 calls per registered descriptor group.

`archive.py` regrades 44 distinct original clock tables with 5,564 comparison groups and 21,240 arm observations. The later XWD archive contains two additional paths to identical earlier palette tables. Each table names the original source revision, upstream origin, bundle and member. The SGI width, vector and stdlib selection matrices retain their full historical arm sets. The fresh fixed-address SGI study selects the four arms from the original fixed-address experiment.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/images/archive.py
```

The original XWD records distinguish the first separate binaries with differing link layouts, the subsequent matched relinks, the four-descriptor resident programs, the six-descriptor FFmpeg, and the separately installed normal products. The fresh controls qualify decoded planes, encoded packets or complete command output before recording clocks. XWD uses the independent X.org pixel output for its decoded-plane checks. The archive preserves the original quiet-sibling counts and the first measurements alongside the later placement controls. The fresh release/Git product observations are ordinary Linux runs. Their timings are distinct from the original reserved cohorts.

## Source and licenses

The port modules retain their original SPDX identifiers. FFmpeg 8.1.1 and the FFmpeg code in patch context retain their upstream terms. The source staging command includes the repository `LICENSE`, `NOTICE` and the upstream FFmpeg license texts in `ports/ffmpeg/upstream/licenses/`. Generated checked C and headers retain the source and runtime provenance of their corresponding port. The SGI, Sun Raster and Targa FATE media stay on the upstream sample service and are fetched separately. XWD fixtures contain a pattern drawn by the recorded Xlib producer and captured from an X.org virtual framebuffer.

The prepared default and full scopes, output checks and command times are listed in the [registered image measurements](DEFAULTS.md).
