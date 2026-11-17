# Audio panning

FFmpeg's `pan` filter maps or mixes channels. [parse.vive](parse.vive)
parses named and numbered channels, tracks which inputs and outputs have
already been used, and distinguishes a simple permutation from a gain matrix.
[matrix.vive](matrix.vive) resolves channel names against the input layout.
It selects one source plane per output for a pure map. For a mix, it divides
each row marked with `<` by the sum of its absolute coefficients, preserving
FFmpeg's handling of near-zero rows.

[frame.vive](frame.vive) allocates the output frame, asks libswresample to
convert its samples and transfers frame properties and ownership. The native
adapter exposes the AVChannelLayout, sample conversion, frame and logging
APIs. It also calls the platform floating scanner used by FFmpeg so textual
coefficients, including hexadecimal floats and NaNs, retain their meaning.

Build both registered variants from the pinned FFmpeg 8.1.1 archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.pan.build stock --out /tmp/pan --archive ffmpeg.tar.gz
python3 -m avfilter.pan.build vive --out /tmp/pan --archive ffmpeg.tar.gz
python3 -m avfilter.pan.check /tmp/pan/stock/ffmpeg /tmp/pan/vive/ffmpeg
cc ports/ffmpeg/avfilter/pan/check_frame.c /tmp/pan/link/libvive_pan.a -o /tmp/pan/check_frame
/tmp/pan/check_frame
make -C /tmp/pan/vive fate-filter-pan-{mono1,mono2,stereo1,stereo2,stereo3,stereo4,upmix1,upmix2,downmix1,downmix2}
```

The differential check covers the twelve packed and planar sample formats,
sixteen-bit PCM output, frame checksums and timing, layout and expression
refusals, and the effective matrix FFmpeg prints. The frame test injects
allocation and layout-copy errors and checks the downstream status.
