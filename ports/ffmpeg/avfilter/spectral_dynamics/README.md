# Spectral dynamic range control

FFmpeg’s `adrc` applies an AVExpr transfer curve to the power of each real Fourier bin. [dynamics.vive](dynamics.vive) selects the FFT size, builds its periodic Hann window, computes the per-bin attack and release envelope and mixes the overlapping inverse transforms. The five internal frame buffers hold only values reused across transforms or frames.

[frame.vive](frame.vive) owns the input/output frames, controls activation and slicing, and replaces the transfer expression only after parsing and setting the new option succeed. The adapter exposes FFmpeg’s AVTX, AVExpr, frame buffers and graph callbacks.

The upstream filter reads an entire hop from the input even on the final short frame. The checked filter reads its logical sample count and fills the rest of the hop with zero. The differential compares this frame to a stock input explicitly padded with the same zeros.

Run `python3 -m avfilter.spectral_dynamics.check STOCK/ffmpeg VIVE/ffmpeg --api` with `ports/ffmpeg` on `PYTHONPATH`. The tests cover all three FFT sizes, live and rejected commands, channel selection, disabled intervals, final frames, metadata and all four caller rounding modes.
