# DCA, On2 AVC and Vorbis codebooks

The FFmpeg 8.1.1 DCA, On2 AVC and Vorbis decoders use checked Surface tables for their numeric codebooks, synthesis filters, windows and channel-order maps. The DCA and Vorbis encoders share the same data. The normal FFmpeg objects define the original static arrays, including their signed element types, dimensions, linkage and requested alignment. The existing C pointer tables and channel-layout records still point into those arrays.

| Release source | Arrays | Numeric entries | Native bytes |
| --- | ---: | ---: | ---: |
| libavcodec/dcadata.c | 56 | 57,311 | 93,724 |
| libavcodec/on2avcdata.c | 34 | 46,386 | 156,375 |
| libavcodec/vorbis_data.c | 10 | 8,480 | 33,728 |

Each `.vive` file holds the word representations, including the exact IEEE binary32 and binary64 coefficients. Its `.abi` file records the enclosing native declaration. The package reads the checked words from `nativeC tables` and emits C static initializers at build time. Decoding requires no table allocation, initialization routine or per-element foreign call.

To reproduce the import, run `python3 import_tables.py FFMPEG_SOURCE CONFIGURED_FFMPEG_BUILD`. The shared importer reads the 8.1.1 C declarations, expands their macros, and accounts for aggregate zero initialization. Clang evaluates array dimensions and distinct typed scalar expressions in the declaring codec’s compilation context. It emits the Surface source, ABI descriptions and configure/source patch.

The data comes from FFmpeg n8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Each module retains its upstream authors and license. [LGPL-2.1-or-later](../upstream/licenses/COPYING.LGPLv2.1)

## Verification

Run `python3 check.py --stock STOCK_BUILD --checked CHECKED_BUILD --include GENERATED_INCLUDE_ROOT --samples FATE_SAMPLES --out SCRATCH` and `make -C CHECKED_BUILD fate-dca fate-vorbis fate-on2avc`. Both builds need the relevant public codecs and FATE prerequisites. The check compares every initialized byte, including the private windows and padding entries, and checks symbol binding, alignment, generated header dependencies and consumer relocations. It compares the normal executables' decoded PCM and encoded DTS and Ogg outputs.
