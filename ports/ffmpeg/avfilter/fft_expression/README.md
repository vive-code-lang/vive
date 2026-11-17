# Frequency-domain expression filter

FFmpeg’s `afftfilt` lets an expression read each bin and the spectrum of any input channel. [frame.vive](frame.vive) compiles each channel’s expressions, schedules the forward transforms, evaluates all channels against a stable input spectrum, then runs the inverse transforms. The original implementation interleaves evaluation and inverse transforms, overwriting a channel’s spectrum while another expression can still read it.

[spectrum.vive](spectrum.vive) prepares overlapping audio windows, builds the conjugate spectrum, sums reconstructed windows and preserves partial frames at EOF. An even transform has a unique Nyquist bin. Odd lengths instead mirror the highest positive bin. Upstream 8.1.1 starts that mirror one bin too early and reads before its temporary buffer for the last bin. The adapter uses FFmpeg’s AVTX, AVExpr, frame and graph APIs. The shared FIR window math runs under the caller’s floating-point environment.

Run `python3 -m avfilter.fft_expression.check STOCK/ffmpeg VIVE/ffmpeg --api` with `ports/ffmpeg` on `PYTHONPATH`. Swapping channels before a stock identity transform provides an independent reference for cross-channel expressions. An odd-length rectangular transform must reproduce its input within floating-point FFT error.

A flat-top analysis window includes negative coefficients. FFmpeg takes their square root and generates quiet NaNs. On x86, when the overlap sum receives two quiet NaNs with opposite signs, the sign can differ between builds. The test checks each finite bit and every NaN’s payload and quiet bit, and independently recomputes each frame checksum. Stock and Surface differ only in the quiet-NaN sign for this case.
