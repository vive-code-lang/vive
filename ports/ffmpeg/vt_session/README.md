# VideoToolbox decoder sessions

FFmpeg's VideoToolbox codecs share one decode session. [config.vive](config.vive) builds CoreMedia's compressed-video configuration and CoreVideo buffer attributes. [decode.vive](decode.vive) submits samples, waits for asynchronous output, and restarts a decoder that reports an invalid or malfunctioning session. The output callback retains each image until [picture.vive](picture.vive) attaches it to an AVFrame. A resolution or pixel-format change creates a new hardware frame context while frames already handed to the caller keep their original context.

[lifetime.vive](lifetime.vive) manages device and frame initialization, frame parameters and teardown. [packets.vive](packets.vive) handles frame boundaries, including paired ProRes fields.

Enable `--enable-libvive-vt-session` in a VideoToolbox-capable FFmpeg build. [vt_bitstream](../vt_bitstream) constructs the codec configuration records and [vt_frames](../vt_frames) maps and transfers decoded pixel buffers. Apple’s SDK executes the decode.

On macOS, `python3 ports/ffmpeg/vt_session/check.py /path/to/stock /path/to/checked` compares asynchronous output, reference ownership, allocator failure, resize and display state. The [session probe](../vt_bitstream/tests/hardware/) compares pixels from recordings and measures actual hardware use.
