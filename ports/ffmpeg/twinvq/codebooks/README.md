# MetaSound, TwinVQ and RealAudio Lossless codebooks

FFmpeg's native MetaSound and TwinVQ decoders share five spectral tables. They also use codec-specific vector-quantization tables and Bark scale data. The RALF lossless decoder builds its VLC tables from six arrays. The checked build projects the Surface data into the original FFmpeg declarations at compile time.

TwinVQ stores 79 of its arrays in a single record. Its decoder relies on this contiguous storage. The generated header supplies the designated initializers for the original record, preserving every field offset. RALF's largest table has three banks of 28,000 entries. Each bank has a separate name in the Surface source, and the native decoder uses the original three-dimensional array.

| FFmpeg source | Arrays or array fields | Entries | Bytes |
| --- | ---: | ---: | ---: |
| metasound_data.h | 133 | 107,204 | 214,408 |
| metasound_twinvq_data.h | 5 | 6,176 | 24,704 |
| twinvq_data.h | 102 | 80,005 | 160,849 |
| ralfdata.h | 6 | 97,452 | 97,452 |

Run `python3 import_tables.py FFMPEG_SOURCE CONFIGURED_FFMPEG_BUILD` to reproduce the import. Each source records its FFmpeg n8.1.1 revision, author and license. [LGPL-2.1-or-later](../../upstream/licenses/COPYING.LGPLv2.1)

Run `python3 check.py --stock STOCK_BUILD --checked CHECKED_BUILD --include GENERATED_INCLUDE_ROOT --samples FATE_SAMPLES --out SCRATCH` to compare every array and field, the record offsets, linked symbols and public decoder output. Upstream supplies `fate-twinvq` and `fate-ralf`. For MetaSound, the checker generates mono and stereo WAVE inputs for all 16 format tags and decodes long, short and medium windows. The two upstream sample files are partial captures. Stock and checked FFmpeg emit matching PCM through their ends.
