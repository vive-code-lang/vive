# AMR decoder field and pitch reconstruction

The AMR decoder provider replaces speech-frame bit unpacking in both registered FFmpeg AMR decoders. `reorder.vive` clears the frame and gathers the bits for each field. The narrowband tables hold bytes and the wideband tables hold native-endian 16-bit words. FFmpeg supplies the selected table, its size and the destination frame through its existing decoder callback. The speech synthesis and decoder state remain in FFmpeg.

The wideband decoder also uses `pitch.vive` to turn each adaptive codebook index into an integer and fractional pitch delay. It carries the base for relative indices across subframes. All nine modes share one quarter-sample calculation, with separate rounding for half- and quarter-sample resolution. FFmpeg uses the result to interpolate its excitation buffer.

The narrowband decoder uses `narrowband_pitch.vive` for all eight speech modes. It expresses the relative and absolute indices in sixths of a sample, so the one-third and one-sixth grids share one division for the integer lag and fractional phase. FFmpeg stores the new lag and passes the phase to its existing interpolation routine.

For the six narrowband modes through 7.95 kbit/s, `narrowband_pulses.vive` decodes the fixed-codebook pulse positions and signs. At 5.9 kbit/s, two coincident pulses contribute a single pulse to synthesis.

At 12.2 kbit/s, `acelp_pulses.vive` decodes five track pairs from checked views of the input indices and Gray table, writing the pulse positions and floating-point signs into FFmpeg’s fixed codebook.

At 10.2 kbit/s, two base-five triplets and a final pulse pair select eight positions. The narrowband path shares signed-pair placement with the five-track decoder.

The narrowband gain decoder owns all five quantization tables. It selects either a joint pair or two separate gains and writes the two binary32 results into FFmpeg’s decoder state.

Build stock and Vive from the same FFmpeg 8.1.1 archive. The Vive build enables `--enable-libvive-amr-bits`. Pass `--local-exports` to compile the checked routine inside the decoder translation units.

```sh
python ports/ffmpeg/amr_bits/build.py stock --cc clang --archive "$archive" --out "$build"
python ports/ffmpeg/amr_bits/build.py vive --cc clang --archive "$archive" --out "$build"
python ports/ffmpeg/amr_bits/check.py --stock "$build/stock/ffmpeg" --selected "$build/vive/ffmpeg" --out "$results"
```

The comparison decodes all 17 speech modes to signed 16-bit and floating-point PCM. It also exercises mode changes, multichannel headers and truncated final frames. Supply a directory of `.amr` or `.awb` files with `--extra-inputs` to compare additional recordings. The checker keeps the complete PCM and diagnostics for each program.
