# Virtual bass

FFmpeg 8.1.1's `virtualbass` filter copies stereo planar double audio to the front channels of a 2.1 frame and synthesizes its low-frequency channel. [bass.vive](bass.vive) calculates the state-variable filter coefficients, preserves the two delay values between frames, and applies the nonlinear bass curve. Strength changes take effect at the next frame. FFmpeg advertises an internal timeline for this filter and continues synthesizing bass when its timeline expression is false.

[filter.vive](filter.vive) selects the input and output channel layouts, requests the output frame, and transfers ownership on success and failure. The [adapter](virtualbass_adapter.h) binds FFmpeg's frames, format lists and allocator. The generated sample worker calls the platform's tangent, arctangent and sine.

From the repository root, build the control and the checked filter from the same pinned FFmpeg source archive. The differential check compares packed double samples, frame checksums and speaker layout, including nonfinite inputs, runtime commands and a refused mono layout.

```sh
PYTHONPATH=ports/ffmpeg python3 -m avfilter.virtualbass.build stock --out /tmp/virtualbass --archive /path/to/ffmpeg.tar.gz
PYTHONPATH=ports/ffmpeg python3 -m avfilter.virtualbass.build vive --out /tmp/virtualbass --archive /path/to/ffmpeg.tar.gz
python3 ports/ffmpeg/avfilter/virtualbass/check.py /tmp/virtualbass/stock/ffmpeg /tmp/virtualbass/vive/ffmpeg
```
