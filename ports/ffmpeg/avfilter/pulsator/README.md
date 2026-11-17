# Stereo pulsator

[oscillator.vive](oscillator.vive) implements FFmpeg’s five pulse waveforms, tempo/period/frequency controls and stereo wet/dry mix. Both channels advance together. A single stored phase drives two waveform lookups with their own offsets. Pulse width changes the lookup phase while the oscillator clock keeps its normal rate.

[frame.vive](frame.vive) negotiates packed stereo doubles and controls frame ownership. A writable input is transformed in place. For a retained input, the adapter allocates an FFmpeg frame, copies its properties and exposes disjoint input/output buffers.

Run `python3 -m avfilter.pulsator.check STOCK/ffmpeg VIVE/ffmpeg --api` with `ports/ffmpeg` on `PYTHONPATH`. The public tests compare raw samples, checksums and timestamps for every waveform, including clipping at both width limits, offsets of exactly one cycle and frequencies greater than the sample rate. The public API check retains a source buffer and verifies samples, timestamps and metadata across all four floating-point rounding modes.
