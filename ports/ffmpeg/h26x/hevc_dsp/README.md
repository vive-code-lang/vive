# HEVC decoder DSP

FFmpeg 8.1.1 calls [the Surface workers](transform.vive) for inverse DCT, the alternate intra luma sine transform, DC-only blocks, inverse quantization, residual DPCM, clipped residual addition and PCM block reads. The `hevc-dsp` feature builds the entire software callback table directly from Surface for 8-, 9-, 10- and 12-bit decoding. The stock configure profile builds FFmpeg’s native CPU dispatch. Both expose the upstream interpolation coefficient tables to their other consumers. [Motion compensation](../hevc_mc/motion.vive) uses the [shared H.265/H.266 interpolation](../interpolation.vive) with HEVC’s quarter-pel luma and eighth-pel chroma coefficients, signed intermediate planes, and uni- and bidirectional weighting. [SAO](../hevc_filter/sao.vive) and [deblocking](../hevc_filter/deblock.vive) own the loop-filter sample decisions. The DCT and sine transforms share a separable two-pass implementation. The cosine basis comes from one 33-entry table and the cosine symmetries.

Build stock and checked tools from the [pinned FFmpeg archive](../../upstream/build.py). Pass the archive path as `ARCHIVE` and choose a scratch directory as `OUT`.

```sh
P=ports/ffmpeg/h26x/hevc_dsp
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
cc -O2 -I"$OUT/stock" -I"$OUT/src-stock" -I"$OUT/src-stock/libavcodec" -I"$OUT/link" \
   "$P/check.c" "$OUT/stock/libavcodec/libavcodec.a" \
   "$OUT/stock/libavutil/libavutil.a" "$OUT/link/libvive_hevc_dsp.a" -lm -o "$OUT/check"
"$OUT/check"
```

The motion and filter callback drivers build the same way. Substitute [the motion driver](../hevc_mc/check.c), [the SAO driver](../hevc_filter/check_sao.c) or [the deblocking driver](../hevc_filter/check_deblock.c) for `$P/check.c` in the command above. They compare full planes and padding against the independent stock DSP implementation.

The transform comparison exercises transform cutoffs and saturation, both stride directions, retained padding, and the PCM bit cursor at every starting bit offset. For public decoder coverage, run the upstream FATE targets below in each build directory with `SAMPLES` pointing to the FATE corpus.

```sh
make SAMPLES="$SAMPLES" fate-hevc-conformance-ipcm_A_NEC_3 \
  fate-hevc-conformance-IPCM_A_RExt_NEC fate-hevc-conformance-IPCM_B_RExt_NEC \
  fate-hevc-conformance-TSKIP_A_MS_3 fate-hevc-conformance-WP_A_MAIN10_Toshiba_3
```
