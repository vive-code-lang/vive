# Cascaded audio equalizers

The five registered filters share one buffer and slice dispatcher. Surface designs the filter sections, keeps each channel's two history samples per section, and recalculates coefficients after a successful runtime command. Butterworth cutoff sections use a transposed direct form. Tilt sections keep the previous input and filtered output.

The band-pass and band-stop designs share pole pairing, then specialize their numerators before native compilation. This exposes each complete coefficient loop to Clang, including its multiplication order, vector lanes and scalar tail. At and above Nyquist the Butterworth filters pass the original frame through, including a shared frame.

From the repository root:

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.cascade_eq.build stock --out /tmp/cascade-eq --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.cascade_eq.build vive --out /tmp/cascade-eq --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.cascade_eq.check /tmp/cascade-eq/stock/ffmpeg /tmp/cascade-eq/vive/ffmpeg --native
```

The comparison checks original PCM bytes and frame timing across the five filters, both planar precisions, odd and even orders, runtime updates and disabled intervals. The public API check compares output bytes from retained input buffers under each native rounding mode, including signed NaNs from a degenerate pole.
