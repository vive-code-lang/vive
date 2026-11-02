# Affine PCM windows and stereo peaks

The peak meter reads two planar channels of signed little-endian S16 or S32 PCM and writes an eight-bit peak per stereo frame. The fixtures are the original 44,100-frame outputs of the registered FFmpeg 8.1.1 resampler. Each run checks the full peak plane and both output guards before timing. A short destination publishes the complete prefix and refuses the remaining frames.

Use the two 1,024-frame prefixes for a quick comparison. The plain and misaligned inputs exercise every original frame. The fragment starts nine frames into each plane, and the short destination accepts 4,087 of 4,096 requested frames.

    ./benchmarks/bench run 'audio-stereo-peaks-*-prefix'
    ./benchmarks/bench run 'audio-stereo-peaks-*'

The historical affine-window study also measured integer FIR inside the registered stereo resampler. Its denominator is a complete stream conversion from 48,000 to 44,100 frames. The peak meter's denominator is a completed stereo frame.

The vectorization study runs one paired block on all four original S16/S32 full and short-destination inputs. Each block checks the generated Core arm and all four fitted/guarded Clang controls. Use `--full` for the original 15 paired blocks and median intervals, or `--blocks N` to set the schedule. The first command below compiles the two control libraries and records their Clang vectorization remarks. The second loads those libraries and measures the same PCM again.

    ./benchmarks/bench study core-stereo-peak-vectorization --built /tmp/peak-build --out /tmp/peak-source --full
    ./benchmarks/bench study core-stereo-peak-vectorization --built /tmp/peak-build --controls /tmp/peak-source --out /tmp/peak-quick
