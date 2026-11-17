# Headphone crossfeed

FFmpeg 8.1.1 registers `crossfeed` for packed stereo binary64 audio. In
streaming mode the Surface worker splits each stereo pair into its mid and
side signals, runs the side signal through one transposed biquad, and
recombines them. Runtime option changes recalculate the five coefficients and
preserve the two delay values.

Block mode holds two adjacent blocks. A forward pass filters the side signal
across both, saving state at their boundary. A backward traversal filters the
result with zero initial state. The first block can then be emitted while the
second remains available for the next input or EOF. Surface owns this storage
layout, the one-block timestamp delay, internal timeline editing and EOF drain.
FFmpeg provides frame storage, link events, option parsing and libm functions.

On a short final frame the Surface worker supplies zeros for the missing
input pairs and emits the original duration. FFmpeg 8.1.1 reads up to an entire
block even when the input frame contains fewer pairs. The differential check
uses the original full-block filter on explicitly zero-extended PCM for this
case and compares the exact retained prefix, timestamps and checksum.

From the repository root, using the pinned FFmpeg archive:

```sh
PYTHONPATH=ports/ffmpeg python3 -m avfilter.crossfeed.build stock --archive "$archive" --out "$build"
PYTHONPATH=ports/ffmpeg python3 -m avfilter.crossfeed.build vive --archive "$archive" --out "$build"
python3 ports/ffmpeg/avfilter/crossfeed/check.py "$build/stock/ffmpeg" "$build/vive/ffmpeg"
```
