# Shine encoder wrapper

When FFmpeg enables `libshine` and the checked MPEG audio provider, its registered encoder uses Surface to configure Shine, append its output, recognize complete MPEG frames, pair them with queued input timestamps, and flush and close the encoder. Shine still performs the fixed-point MP3 encoding. [Surface wrapper](shine.vive) · [Native bindings](adapter.h)

On Apple M5 Max and F89 x86-64, Shine 3.1.1 matched stock for seven public `libavcodec` cases and four FFmpeg commands. The API cases returned 21 packets containing 9,989 bytes. A rejected bitrate, an allocation failure, a short final input and repeated draining matched. Stock and checked both returned 255 with 433 output bytes at 32 kHz stereo and 96 kb/s. The 128 kb/s encode at the same sample rate returned 0 on both.

FFmpeg's `DEBUG` build emitted the same 103 header callbacks as stock on each host. The ordinary builds emitted zero header callbacks. The comparison records each callback's original format string and rendered arguments. [DEBUG comparison](../debug.py)
