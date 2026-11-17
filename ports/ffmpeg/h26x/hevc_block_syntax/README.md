# HEVC SAO syntax and PCM blocks

[SAO parameter decoding](sao.vive) chooses the left or upper coding-tree neighbour, reads or inherits the syntax elements, handles shared chroma modes, and writes signed scaled offsets. Unused fields retain their input values. The adapter supplies the registered CABAC readers and offsets into the native SAOParams record.

[PCM coding](pcm.vive) sizes the entropy substream, sequences deblocking and reader initialization, and dispatches each chroma plane at its subsampled position. The decoder’s HEVC DSP table supplies the actual sample writer. The same module marks PCM deblocking-bypass coverage in a picture-edge block.

Build the registered FFmpeg 8.1.1 decoder from the repository root with `ARCHIVE` set to the pinned FFmpeg source tarball.

```sh
P=ports/ffmpeg/h26x/hevc_block_syntax
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
python3 "$P/check.py" "$OUT/stock" "$OUT/link/libvive_hevc_block_syntax.a"
```

The direct stock comparison checks which arithmetic syntax bins get consumed and compares every byte of the SAO record across enabled/disabled components, boundary availability, merge decisions, SAO modes and 8–12-bit samples. The upstream HEVC FATE corpus covers these workers through decoding, including PCM in Main and the 10- and 12-bit range-extension profiles.
