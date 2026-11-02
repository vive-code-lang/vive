# Registered AllRGB and AllYUV instruction profiles

These three studies rebuild the FFmpeg 8.1.1 source filter that enumerates every 24-bit color in a 4096 × 4096 image. The historical client requests one frame at 5 fps for 0.2 seconds. It checks all pixel bytes, padding and canaries, then makes a retained frame writable, verifies that the retained bytes survived and drains the graph. It inspects 50,855,870 backing bytes for RGB24 and 51,904,314 for planar YUV444P. The input is generated entirely inside the registered AVFilter graph.

| Selector | Original observation | Marks |
| --- | --- | ---: |
| `ffmpeg-allrgb-registered-row-instructions` | All 4,096 calls to the checked row export while painting one frame | 16 |
| `ffmpeg-allrgb-registered-paint-instructions` | One native or checked `allrgb_fill_picture` or `allyuv_fill_picture` callback | 18 |
| `ffmpeg-allrgb-registered-whole-instructions` | The complete registered client, including process startup, allocation and exhaustive frame checks | 18 |

The default compares two original AllRGB programs. The row comparison uses the preceding and selected checked issuers. Paint and whole-process comparisons use stock FFmpeg C and the selected checked issuer. Each measured child validates its entire output. `--all` runs every mark for the selected region, including AllYUV and the later source releases. `--edition shipping --all` measures both frozen Core issuers on both original formats. Stock FFmpeg participates in the paint and whole-process scopes. `--check-only` also exercises a zero-duration graph and a three-frame negative-stride control using the original client's expected outputs.

```sh
./benchmarks/bench study ffmpeg-allrgb-registered-row-instructions -- --cache /tmp/allrgb
./benchmarks/bench study ffmpeg-allrgb-registered-paint-instructions -- --all --cache /tmp/allrgb --artifacts /tmp/allrgb-paint
./benchmarks/bench study ffmpeg-allrgb-registered-whole-instructions -- --edition shipping --all --cache /tmp/allrgb --artifacts /tmp/allrgb-shipping
```

Cold preparation builds the builtin FFmpeg 8.1.1 release with Clang, zlib and static FFmpeg libraries. Supply an existing matching Linux SDK with `--sdk PATH`. The optional `--before-core` and `--after-core` accept the built b5df8260c and c6014b6e7 Core directories. Historical preparation reads the registered client, adapter and runtime headers from public Git and compiles the seven original generated C units for each provider. The later two held issuers agree byte-for-byte in all seven units and objects, as do the later two selected issuers. The full historical mode still executes every recorded source-stage observation separately. [Original source roles and 52 counters](originals.json) · [Compiler-issued C](issued-c.json.gz) · [Original link recipe and complete outputs](registered.json)

FFmpeg and the checked testsrc port use LGPL-2.1-or-later. The issued C in this directory comes from those checked sources. The historical runtime headers come from their original public Vive Git revisions. [FFmpeg license](../../../../ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1) · [Vive notices](../../../../NOTICE)

## Linux source qualification

All 49 original provider objects rebuilt byte-for-byte. All 34 named row and paint marks reproduced the original guest instructions exactly. The statically linked registered client also reproduced its exclusive instruction count in all 18 whole-process profiles. The fresh whole totals were 50,447 to 53,786 instructions lower, accounted for by the dynamic loader and libc. The fresh source-built SDK and the retired original stock SDK have different GNU build IDs. [Full per-role instruction counts and exclusive attribution](qualification-linux.json)

The frozen before and after issuers agreed on both row and paint counts. Stock RGB paint took 92,315,653 guest instructions against 117,604,371 for the checked callback. Stock YUV paint took 171,106,327 against 155,754,524 checked. In the RGB fast path, changing an indexed destination to an advancing pointer let Clang emit four pixels per loop iteration instead of two. The same change worked with either a 32-bit or 64-bit logical counter. All nine checked variants passed 94 direct row tests each, including partial writes, invalid rows, null inputs and guard bytes. Each of the ten control programs also passed the original complete registered-frame check.

| Checked RGB row | Registered paint Ir | Row symbol bytes |
| --- | ---: | ---: |
| Shipping generated C, Clang O2 or O3 | 117,604,371 | 229 |
| Structured loop with indexed destination, 32-bit or 64-bit counter | 117,604,371 | 230 |
| Structured loop with advancing pointer, 32-bit or 64-bit counter | 92,434,451 | 262 |
| Unchanged C, forced four-way unrolling | 92,434,451 | 415 |

After preparing the shipping paint products, run the advancing-pointer control with `python3 -I -S -B benchmarks/studies/ffmpeg/allrgb_profiles/controls.py --cache /tmp/allrgb --artifacts /tmp/allrgb-control`. Add `--all` to reproduce all ten compiler and cursor treatments. These measurements count guest instructions on Linux x86-64. [Controlled lowering and complete witnesses](controls.py)
