# Registered MJPEG decoder lifetime

`lifecycle.vive` initializes the decoder, tries external Huffman tables, restores defaults after a rejected table, flushes SMV output and closes partially initialized contexts. Defaults use the same Annex K data as the standalone JPEG decoder. `huffman.vive` expands the JPEG length histogram and AC symbols for FFmpeg's generic VLC constructor. FFmpeg owns the frame buffers, table allocations and CPU-selected DSP functions.

The direct differential builds a control from the pinned FFmpeg source. It compares raw and compiled Huffman tables, frame ownership, field order, cursor position and state after failed allocations, fallback and repeated close.

```sh
python3 ports/ffmpeg/mjpeg/lifecycle/check.py --stock "$stock" --link "$link" --work "$scratch"
```

The original MJPEG, AMV, SMVJPEG, MJPEG-B and MxPEG decoders use this lifecycle; the GoToMeeting decoder also uses its Huffman constructor. FFmpeg's `fate-amv`, `fate-smvjpeg` and `fate-g2m` exercise these entry points on upstream media.
