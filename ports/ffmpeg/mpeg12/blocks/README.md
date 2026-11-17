# MPEG video macroblock and coefficient decoding

The [macroblock decoder](macroblock.vive) selects the MPEG-1 or MPEG-2
I/P/B syntax, decodes motion and dual-prime predictions, updates frame and
field predictors, and reconstructs coded blocks. The [coefficient decoder](decode.vive)
reads the FFmpeg run/level tables, escapes, DC predictors, quantization
matrices and mismatch parity. The same block worker serves the PS2 IPU
decoder. The native adapter binds FFmpeg's picture state, VLC tables and
diagnostics.

Enable `--enable-libvive-mpeg12-blocks` alongside the MPEG video decoders.
Run the two native differential oracles against a stock and a checked build.

```sh
python3 ports/ffmpeg/mpeg12/driver.py ports/ffmpeg/mpeg12/blocks/check.c "$stock" "$checked"
python3 ports/ffmpeg/mpeg12/driver.py ports/ffmpeg/mpeg12/blocks/macroblock_check.c "$stock" "$checked"
```

On M5 Max, the 8,192 MPEG-1 coefficient traces matched, including 1,890
damaged streams. All 6,144 I/P/B macroblock traces matched, including 766
rejections. They compare bit consumption, skip and mode flags, motion history
and selectors, predictors, partially written coefficients and return values. The same coefficient and macroblock traces matched on the Xeon Platinum 8573C in both native delivery modes.
The registered MPEG-1/2 decoders also passed all 13 enabled upstream FATE
references and the [held-out streams](../check.py).


The [slice reader](slice.vive) parses macroblock addresses and stuffing,
updates skipped-block predictors and exported motion-vector maps, and
recognizes field, D10, MXF and alpha slice endings. FFmpeg binds the native
output pictures, rows and hardware callback interface.


The [PlayStation 2 IPU decoder](ipu.vive) reuses the MPEG coefficient
decoder for its six-block pictures. Its [packet reader](ipu_stream.vive)
finds frame markers across input chunks and parses the container header.
On M5 Max and Xeon Platinum 8573C, both native delivery modes matched
stock for 48 decoded pictures with MPEG-1/2 books, vertical scans, odd
dimensions and quantization changes. The 16 damaged inputs yielded the
same errors. Run the registered comparison with
`python3 ports/ffmpeg/mpeg12/blocks/ipu_check.py "$stock" "$checked"`.
