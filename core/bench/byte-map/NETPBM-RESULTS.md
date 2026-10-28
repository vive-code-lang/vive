# Registered Netpbm decoding with checked 16-bit endian maps

On a 960×540 raw grayscale image, the previous Vive compiler took 486.89 µs per frame inside the registered FFmpeg decoder. With the checked two-byte loop it took 46.44 µs. Stock FFmpeg took 46.74 µs. For 16-bit RGB the same three medians were 1,482.54, 218.30 and 219.29 µs. In the complete file-to-raw-pixels CLI, the new compiler used 15.7% and 15.5% less CPU per frame than its parent by paired median on those two inputs. Both CLI intervals against stock crossed one. [Raw groups](netpbm/groups.jsonl.gz)

The source program asks an ordinary byte map to exchange the lanes of an unsigned 16-bit sample. Core recognizes the checked instructions and emits a counted prefix loop. It then executes the original final pair and the caller’s continuation. The prefix uses two-byte unaligned copies around a scalar byte swap, which Clang can vectorize. Overlaps, short views and mapper refusals retain the original scalar behavior. The same selection applies in both endian directions. [Lowering and proof scope](FORWARD16.md)

## Measurements

Each time is the median process CPU in microseconds per decoded frame. Ratios are medians of within-group ratios, with the first and third quartiles in brackets. Each of the 12 cells has 24 accepted groups. The 8-bit rows control for a decoder path that does not call the specialization. [CPU and wall-time reducer](netpbm/summarize.py)

| Wire input | Measurement | Stock C µs | Vive parent µs | New Vive µs | New / parent | New / stock |
|---|---|---:|---:|---:|---:|---:|
| 64×48 gray16 | Resident | 0.69 | 3.47 | 0.68 | 0.1965 [0.1960, 0.1969] | 0.9941 [0.9894, 0.9979] |
| 64×48 gray16 | CLI | 25.62 | 27.26 | 25.53 | 0.9305 [0.8886, 0.9361] | 0.9952 [0.9594, 1.0074] |
| 64×48 RGB48 | Resident | 1.05 | 9.32 | 1.01 | 0.1088 [0.1086, 0.1090] | 0.9635 [0.9558, 0.9764] |
| 64×48 RGB48 | CLI | 39.32 | 45.23 | 39.58 | 0.8626 [0.8266, 0.8899] | 1.0063 [0.9714, 1.0234] |
| 960×540 gray16 | Resident | 46.74 | 486.89 | 46.44 | 0.0954 [0.0917, 0.0974] | 0.9813 [0.9606, 1.0065] |
| 960×540 gray16 | CLI | 2,358.14 | 2,781.71 | 2,328.43 | 0.8429 [0.8236, 0.8681] | 1.0026 [0.9678, 1.0252] |
| 960×540 RGB48 | Resident | 219.29 | 1,482.54 | 218.30 | 0.1469 [0.1462, 0.1477] | 0.9937 [0.9884, 1.0002] |
| 960×540 RGB48 | CLI | 7,201.58 | 8,508.12 | 7,104.75 | 0.8455 [0.8199, 0.8738] | 0.9824 [0.9606, 1.0191] |
| 960×540 gray8 | Resident | 15.39 | 14.13 | 14.12 | 0.9997 [0.9871, 1.0032] | 0.9185 [0.9069, 0.9366] |
| 960×540 gray8 | CLI | 1,061.20 | 1,074.94 | 1,061.92 | 0.9903 [0.9684, 1.0214] | 0.9883 [0.9699, 1.0164] |
| 960×540 RGB24 | Resident | 98.96 | 99.63 | 99.89 | 0.9966 [0.9879, 1.0190] | 1.0122 [1.0002, 1.0405] |
| 960×540 RGB24 | CLI | 3,829.57 | 3,814.53 | 3,842.05 | 0.9961 [0.9729, 1.0241] | 1.0037 [0.9745, 1.0271] |

The small RGB CLI had a 1.0063 candidate/stock ratio. In the unmodified large RGB8-per-channel resident path, that ratio was 1.0122 [1.0002, 1.0405]. Both 8-bit controls’ parent-relative intervals crossed one in both modes. These results cover one Linux x86-64 host, six wire inputs from one source image, and one Clang FFmpeg configuration. They do not establish a language-wide speed ratio or characterize other codecs, compilers or architectures.

## Programs, bytes and code size

The Vive baseline was `635a2d493d8c304daabc3b3414931e4330b4c561` and the candidate was `0ffd8d3ec6175821f260ba75b26fc66e70202c5d`. Both compiled the identical registered decoder source and its relative standard-library inputs from the FFmpeg port at `f4f5a67e04f47c6121152881823fb14fd1de1f39`. The benchmark client and fixture generator came from port revision `8e04fb2c9398344849112d7a73aca67321c60dd4`. Stock and Vive use FFmpeg n8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. This reproduction requires the pinned port checkout as well as Core.

Both Vive arms use the same original registered FFmpeg objects and linker command. In a separate 85-export comparison, only the two forward identity maps with opposite 16-bit endian layouts changed generated C. Three generated C exports supply the port’s header, plane and raster implementations. The header and plane translation units were byte-identical. The raster source grew from 26,046 to 26,530 bytes. Compiled with `-std=c11 -O3 -fPIC`, its `.text` grew from 4,478 to 4,862 bytes in GCC 13.3 and from 4,507 to 4,987 bytes in Clang 18.1.3. The unstripped Clang `ffmpeg` executable’s `.text` grew from 2,233,003 to 2,233,483 bytes (+480). [Source selection and examples](FORWARD16.md)

Before timing, stock, the original port, the public-Core parent and the candidate each decoded 1,980 frames across 16 original P1–P6 inputs. Each produced the same 37,476,096 reference pixel bytes. A separate instrumented candidate observed 256 calls on 64×48 gray16 and 227 on RGB48, covering 1,572,864 and 4,184,064 input bytes respectively. Both 8-bit controls recorded zero calls. The timed programs ran without that instrumentation. [Pixel and observer rows](netpbm/pixels.json)

The Core release build completed and its theorem audit checked 6,280 public declarations. Seven additional results in `SwapPair.lean` cover word assembly, actual ordered byte stores, the final load and continuation, and prefix extent. These results assume the witnessed bindings. Whole matcher-to-C correspondence is still open. Source-authored callers check the return value, suffix writes, cleanup and partial refusal. The guarded native harness exercised 2,952 alias, ownership and continuation cases plus 228 protected-page calls per compiler. Ordinary endian maps passed the 648 two-view and 72 captured in-place reference/native sanitizer cases. [Lean results](SwapPair.lean) · [Native controls](continuation.py)

## Capture and replay

A Xeon Platinum 8573C ran one timed process at a time on logical CPU 78, with sibling 79 reserved and process nice value 19. Each cell ran all six arm orders four times. The fixed stock-pilot counts target 90 ms. A resident trial times `avcodec_send_packet` and `avcodec_receive_frame` on a reused context, verifies complete frames outside the timer and checks the input packet. The CLI creates a real FFmpeg process for each batch, writes every raw frame to a pipe and compares every output byte. CLI process time includes startup and output. [Fixture, iterations and linker arguments](netpbm/setup.json)

All 338 attempted groups are retained. The sibling had to supply at least three ticks per arm, with at most 10% busy per arm and 5% across the group. A separate thread with a narrow affinity mask would invalidate the group. Fifty attempts failed the sibling-busy thresholds. All 5,268 measured processes and 36 warmups exited successfully and joined exactly once to the child journal. Across accepted arms the study decoded 15,868,368 resident and 413,712 CLI frames. [Child journal](netpbm/children.jsonl.gz) · [Warmups](netpbm/warm.jsonl.gz)

From `core/`, the first command recalculates all admissions, medians and quartiles from the checked-in process records. The second repeats the capture with prepared programs. Use an available physical core and its idle SMT sibling. The runner expects the three resident executables named `stock`, `baseline` and `candidate` in `MEDIA`, next to the original `.pnm`, `-stream.pnm` and `.raw` fixtures. `STOCK`, `BASE` and `CAND` each contain the corresponding registered `ffmpeg` executable. `OUT` is a new directory. Paths in the archived commands use these roles instead of host-specific locations.

```sh
python3 bench/byte-map/netpbm/summarize.py

taskset -c "$CPU" nice -n 19 python3 bench/byte-map/netpbm/measure.py \
    --driver "$PORT/ports/ffmpeg/pnm/decoder/timing.py" --work "$MEDIA" --out "$OUT" \
    --stock "$STOCK" --baseline "$BASE" --candidate "$CAND" \
    --cpu "$CPU" --sibling "$SIBLING"
python3 bench/byte-map/netpbm/summarize.py "$OUT"
```

For a rebuild, run `lake build nativeC` in each Core checkout. Use the FFmpeg port’s `ports/ffmpeg/pnm/decoder/build.py` to prepare the stock and registered port objects for the pinned upstream archive. Run each `nativeC export` on the port’s `header.vive`, `plane.vive` and `raster.vive` with the original relative imports. Compile the three emitted C units with the candidate or baseline `core/runtime`, archive them as `libvive_pnm_decode.a` and substitute that archive in the original registered FFmpeg link. Link each `timing_client.c` with the corresponding archive and the original client linker arguments in `setup.json`. The port’s `timing.py prepare` generates the packet, pixel and stream files from the retained Netpbm Lena image. The baseline and candidate share the same source inputs, flags, driver and FFmpeg objects.

The FFmpeg team measured a separate port-family compiler (`7d2aa2ec` over `f4f5a67e`). Its timing report is `de296f61cfff374a9a32c410a5065a60ffed2952`, under `ports/ffmpeg/pnm/decoder/endian7d2a-timing.md`. It uses a different compiler representation, a different CPU pair and 30 groups per cell. The table above uses only the public-Core experiment.
