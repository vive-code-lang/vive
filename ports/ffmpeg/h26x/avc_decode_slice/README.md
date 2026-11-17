# H.264 slice execution

The registered slice driver runs the CABAC or CAVLC macroblock decoder, reconstructs accepted macroblocks, filters completed row spans and reports progress. Both entropy modes share macroblock-pair traversal for MBAFF pictures. Each mode keeps its own termination rules. CABAC can finish a truncated slice after the arithmetic decoder reads past the nominal end. CAVLC checks the remaining bits and skip run before choosing the error-resilience range. [Surface driver](decode.vive)

Surface publishes macroblock coordinates before reconstruction, filtering, band callbacks and progress notifications. A completed slice restores its original deblocking mode. Each error returns at the same point as FFmpeg, preserving earlier writes and the temporary mode where applicable. The adapter projects FFmpeg’s picture and slice fields and invokes the registered decoder, allocator, callbacks and error-resilience services. [FFmpeg boundary](avc_decode_slice_adapter.h)

Build stock and registered FFmpeg from the pinned 8.1.1 archive. The service comparison exercises both drivers against the same macroblock, allocation, CABAC, filtering and reporting events. The public decoder comparison checks complete output planes, horizontal-band callback arguments and packet errors on progressive, field-coded and damaged streams.

```sh
P=ports/ffmpeg/h26x/avc_decode_slice
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
python3 "$P/check_public.py" "$OUT/stock" "$OUT/vive"
```
