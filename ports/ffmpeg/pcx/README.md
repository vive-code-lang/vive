# PC Paintbrush

FFmpeg's registered PCX decoder and encoder use Surface with `--enable-libvive-pcx`. The decoder reads raw and RLE scanlines with one to four bitplanes, 2- and 4-bit packed indices, 8-bit indexed color, and planar RGB24. The encoder supports the eight pixel formats advertised by FFmpeg, writes even per-plane pitches, and emits the header and trailing palettes in PCX wire order.

[Header and palette fields](header.vive), [scanline coding](rows.vive), and [raster traversal](raster.vive) define the wire behavior. The [decoder](decode.vive) and [encoder](encode.vive) own their FFmpeg frame and packet through allocation, failure, and publication. Frame and packet storage stays with FFmpeg. The retained encoder scans matching groups in flat and interleaved rows, and the decoder expands an MSB-first bitplane byte into eight palette indices.

Given stock and Vive FFmpeg builds containing `ffmpeg`, `ffprobe` and the static libraries, run:

```sh
python3 ports/ffmpeg/pcx/check.py --stock-build /path/to/stock --vive-build /path/to/vive
```

On Apple M5 Max, all 69 registered cases passed (exit 0). They cover complete encoded packets from eight input formats at three widths and both stride signs, raw and compressed decoding of eight image layouts against independently generated pixels, and five malformed inputs. The [retained PCX study](../../../benchmarks/studies/ffmpeg/reservation_products/images/pcx/README.md) supplies the original guarded-frame client and fixtures.
