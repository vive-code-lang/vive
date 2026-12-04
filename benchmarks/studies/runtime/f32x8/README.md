# Eight-lane FFmpeg resampler compilation fixture

The scalar-input compiler study timed `swr_f32x8_common`, which loads eight samples and eight coefficients per tap group. Its three imported Vive modules are retained here so the measured export can run from a fresh checkout. The fixture comes from `ports/ffmpeg/swresample` at Git revision `5d523711ceceac61f9732f57bf255a801e1946a9`. [Resampler port and upstream notices](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/swresample/README.md#provenance)

The benchmark runner supplies the storage capability directive for compilers that require it. The procedure bodies use the recorded source.

These sources retain the original port's LGPL-2.1-or-later license. Its upstream resampler notice credits Michael Niedermayer, © 2004–2012. [LGPL 2.1](../../../../docs/third-party/ffmpeg-8.1.1/COPYING.LGPLv2.1)
