# Audio exciter

FFmpeg’s `aexciter` drives the input through two high-pass sections, a nonlinear harmonic generator, a DC blocker, two more high-pass sections and an optional low-pass pair. [distortion.vive](distortion.vive) composes the same transposed direct-form II section used by the registered [biquad filters](../biquads/sections.vive). Each channel has fourteen independent history values. [coefficients.vive](coefficients.vive) computes their common parameters once per option change.

[frame.vive](frame.vive) preserves history across commands and processes disabled frames so the filter can resume without dropping samples. An option supplied before format negotiation is retained until the sample rate and channel count are known. Upstream 8.1.1 instead allocates zero-channel history and can overwrite it when the graph later configures stereo.

The command `python3 -m avfilter.exciter.check STOCK/ffmpeg VIVE/ffmpeg --api` compares raw audio, frame checksums, error returns and live changes. Its public API tests cover retained frames and four rounding modes. For an early command it compares the eventual stereo output against stock with the same option set at creation. Set `PYTHONPATH` to `ports/ffmpeg`.
