# Speech and audio coding tables

FFmpeg's native DCA, Vorbis, Windows Media Audio, ATRAC, AMR, EVRC and Cook codecs consume the scalar arrays in these Surface modules. The 12 release files provide 211 arrays with 89,207 entries. They include DCA Huffman lengths, Vorbis encoder codeword lengths and quantizers, speech gain and spectral codebooks, and ATRAC spectra and scale factors. FFmpeg's original object files retain the array dimensions, element types and linkage.

The AMR unpacking maps still obtain their field offsets from C `offsetof` expressions. The Vorbis encoder still sees its original `codebooks[]` and `quant_tables[]` names and can borrow their bytes through its native views. The generated headers supply static initializers for the selected arrays.

The importer reads FFmpeg n8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Clang resolves array dimensions, aggregate padding, signed conversions and float expressions in the declaring codec's compilation context. Run `python3 import_tables.py FFMPEG_SOURCE CONFIGURED_FFMPEG_BUILD` to regenerate the Surface sources, ABI layouts and source patch. Each module retains its original authors. [LGPL-2.1-or-later](../../upstream/licenses/COPYING.LGPLv2.1)

Run `python3 check.py --stock STOCK_BUILD --checked CHECKED_BUILD --include GENERATED_INCLUDE_ROOT --samples FATE_SAMPLES --out SCRATCH` to compare all 162,217 native data bytes and 13 public codec products. The object checks cover static storage, component registration and generated header dependencies. The upstream targets are `fate-dca`, `fate-vorbis`, `fate-atrac`, `fate-amrnb`, `fate-amrwb`, `fate-wmapro`, `fate-wmavoice`, `fate-wma-encode` and `fate-ra-cook`. EVRC uses the mirrored QCP sample in the direct output comparison.
