# HEVC sequence parameter sets

`--enable-libvive-hevc-sps` builds the original FFmpeg HEVC decoder and parser with Surface sequence parameter set handling. The sequence reader handles single-layer and multilayer headers, picture order, coding-block geometry, reference lists, PCM, range extensions, 3D syntax and screen-content palettes. VUI parsing retains FFmpeg’s alternate timing-header retry. Replacing a sequence invalidates its dependent pictures. The standard library compares stored sequence bytes so an exact repeat retains the existing objects. The same lifetime module releases the store on teardown. [Sequence syntax](sps.vive) · [VUI](vui.vive) · [Parameter-set lifetime](sets.vive) · [Byte equality](../../../../core/std/byte_order.vive)

The two readers consume padded input through the shared H.26x fixed-width and Golomb operations. A call into another decoder synchronizes the bit cursor on entry and exit. The C adapter projects FFmpeg structs, allocates and releases reference-counted objects and emits diagnostics. Profile/tier/level, HRD, scaling matrices, reference picture sets and common AVC/HEVC VUI use their existing library interfaces. Their implementations are selected by the corresponding providers in the combined build. [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/hevc/ps.c)

With a built Core compiler, run the following from the repository root. Supply the pinned FFmpeg archive and the upstream FATE samples directory.

```sh
port=ports/ffmpeg/h26x/hevc_sps
python3 "$port/build.py" stock --out /tmp/hevc-sps --archive "$FFMPEG_ARCHIVE"
python3 "$port/build.py" vive --out /tmp/hevc-sps --archive "$FFMPEG_ARCHIVE"
python3 "$port/check.py" /tmp/hevc-sps/stock /tmp/hevc-sps/vive \
  "$FATE_SAMPLES/hevc/hevc-monochrome.hevc" \
  "$FATE_SAMPLES/hevc-conformance/HRD_A_Fujitsu_2.bit" \
  "$FATE_SAMPLES/hevc-conformance/LTRPSPS_A_Qualcomm_1.bit" \
  "$FATE_SAMPLES/hevc-conformance/WPP_C_ericsson_MAIN10_2.bit" \
  "$FATE_SAMPLES/hevc-conformance/IPCM_A_RExt_NEC.bit"
make -C /tmp/hevc-sps/vive SAMPLES="$FATE_SAMPLES" fate-hevc
```

The direct probe compares the reader cursor, return code, SPS ID and complete parameter object against the pinned source on valid and refused inputs. Its lifetime test covers allocation failure, a rejected replacement, a repeated header, equal-length and different-length replacements, and dependent versus unrelated picture parameters. The unchecked-reader probe exercises complete inputs with FFmpeg’s alternate cursor configuration. The file comparisons use both executables to decode frame checksums.

Pass `--local-exports` to the `vive` build to compile the checked workers in the FFmpeg parameter-set translation unit. The ordinary build links them from the Surface archive so their calls are visible in `libavcodec/hevc/ps.o`.

The HEVC port is adapted from FFmpeg’s LGPL-2.1-or-later implementation by Guillaume Martres, Mickael Raulet, Gildas Cocherel and Vittorio Giovara.
