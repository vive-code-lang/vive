# LAME encoder wrapper

FFmpeg's registered `libmp3lame` encoder uses Surface to configure the vendor library, scale planar float input, manage buffered MPEG frames, publish packet timestamps and skip-sample side data, and unwind a partially initialized encoder. The signed 16-bit, signed 32-bit and float paths call LAME's corresponding native encoding APIs. The wrapper uses FFmpeg's configured audio frame queue and allocators. FFmpeg's `--enable-libmp3lame` selection still controls vendor availability. [Surface wrapper](lame.vive) · [Native bindings](adapter.h)

On Apple M5 Max and F89 x86-64, LAME 3.100 matched stock on 16 public libavcodec cases and four FFmpeg commands per host. The API traces included all 148 packets, 85,741 packet bytes, 62 side-data records, timestamps, durations, failures and drain results. The callback comparison also matched three initialization failures, seven buffered-frame and error cases, and the resulting float bits and floating-point exception flags under four rounding modes with native and scalar dispatch. These runs used ordinary FFmpeg builds. [Public cases](cases.py) · [Callback comparison](edges.py)

Run `mpaudio/external/check.py lame --stock "$build" --out "$out"` from `ports/ffmpeg`, then run `mpaudio/external/lame/edges.py --stock "$build" --out "$out"` using the same output directory.

With FFmpeg's `DEBUG` macro enabled, the wrapper matched all 584 stock header callbacks on each host, including the ordering of the joint-stereo fragments before the terminating newline. Ordinary builds emitted zero header callbacks. [DEBUG comparison](../debug.py)
