# Spectral surround upmixing

FFmpeg's `surround` filter accepts stereo, 2.1 and three-front-channel input for 19 output layouts. Its 5.0-side, 5.1-side and 5.1-back inputs upmix to 7.1. The source layout determines whether the filter preserves the center and LFE, creates an LFE from the center magnitude, or synthesizes a missing back or side pair.

| Source | Responsibility |
| --- | --- |
| [setup.vive](setup.vive) | Layout selection, window setup, channel levels, runtime commands and resource cleanup |
| [frames.vive](frames.vive) | Pull one hop, assign channels to slices, order the forward and inverse transforms, settle frames and relay status |
| [window.vive](window.vive) | Analysis and synthesis windows, gain, padding and overlap-add |
| [geometry.vive](geometry.vive) and [spectrum.vive](spectrum.vive) | Phase, magnitude, focus, rotation, LFE generation and speaker reconstruction for each frequency bin |

FFmpeg owns its frame buffers, thread scheduler, window generator and AVTX plans. The checked geometry calls the platform's single-precision math functions. Surface shares a 64-byte scene for each frequency bin across the output speakers. Each speaker owns its temporal smoothing history. A short final hop produces exactly the remaining sample count.

Run these commands from the repository root with the pinned FFmpeg 8.1.1 archive.

```sh
PYTHONPATH=ports/ffmpeg python3 -m avfilter.surround.build stock --out /tmp/surround --archive /path/to/ffmpeg.tar.gz
PYTHONPATH=ports/ffmpeg python3 -m avfilter.surround.build vive --out /tmp/surround --archive /path/to/ffmpeg.tar.gz
python3 ports/ffmpeg/avfilter/surround/check.py /tmp/surround/stock/ffmpeg /tmp/surround/vive/ffmpeg
clang -I ports/ffmpeg/avfilter/surround ports/ffmpeg/avfilter/surround/check_frames.c /tmp/surround/link/libvive_surround.a -o /tmp/surround/check-frames
/tmp/surround/check-frames
python3 ports/ffmpeg/avfilter/surround/check_spectrum.py /tmp/surround/src-stock /tmp/surround/stock --out /tmp/surround/spectrum
```

The registered comparison checks every accepted layout pair, filter commands, frame timestamps and negotiation refusals. Add `--recording /path/to/recording.wav` to compare a second of stereo 16-bit PCM from a real recording.


## Comparing NaNs

The default check compares every PCM byte. The M5 Max matched stock for all
six input layouts, including when every input channel supplied a different
NaN. With Clang 18 on a Xeon Platinum 8573C, finite samples and all 25
single-contaminated-channel runs matched exactly. When several channels
supplied NaNs, stock and Vive sometimes selected different input payloads.

For that comparison, add `--allow-nan-payload-choice`. Each differing word
must be a quiet NaN in both binaries and carry a payload from an input channel
that feeds that output speaker. Frame timestamps and sizes must match. Each
checksum is verified against its binary's own PCM. In the standard 1,539-sample
fixture, the Xeon differed on 3,081 of 12,312 output words for each of stereo,
2.1 and three-front input, and 1,284 words for each of the other three layouts.
Compiling only FFmpeg's original surround filter without loop and SLP
vectorization reproduced the Vive output exactly on the three larger layouts.
That change also altered 1,926 stock words on each smaller layout.
