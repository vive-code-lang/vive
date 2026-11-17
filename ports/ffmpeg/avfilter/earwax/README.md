# Stereo headphone filter

FFmpeg 8.1.1 registers `earwax` for stereo planar signed 16-bit PCM at 44.1 kHz.
The Surface worker keeps the previous 32 stereo pairs in a 128-byte ring.
It applies the two headphone impulse responses to each channel, saturates each
convolution, then mixes the four results into the output pair. Frame boundaries
only change where the worker saves its cursor.

FFmpeg negotiates the format and supplies the input and output frames. Surface
allocates the output through the adapter, then releases the input and forwards
the output with its original properties. The filter needs one output allocation
per frame. It uses no frame-sized scratch buffers.

Build from the repository root with a pinned FFmpeg 8.1.1 source archive.

```sh
PYTHONPATH=ports/ffmpeg python3 -m avfilter.earwax.build stock --archive "$archive" --out "$build"
PYTHONPATH=ports/ffmpeg python3 -m avfilter.earwax.build vive --archive "$archive" --out "$build"
python3 ports/ffmpeg/avfilter/earwax/check.py "$build/stock/ffmpeg" "$build/vive/ffmpeg"
make -C "$build/vive" fate-filter-earwax
```
