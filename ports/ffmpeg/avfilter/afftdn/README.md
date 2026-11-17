# FFT audio denoising

FFmpeg's `afftdn` estimates noise in the spectrum of each audio channel. It processes a hop of roughly 12.5 ms in a window three hops long. The single- and double-precision planar formats use the same filter and their corresponding AVTX transform precision.

- [tables.vive](tables.vive) maps FFT bins to auditory bands, builds their spreading and smoothing tables, and computes the analysis window and its energy. The spreading rows and window energy share an ordered dot product.
- [profile.vive](profile.vive) constructs the 15-band white, vinyl, shellac and custom noise profiles. It also collects observations between sample-noise commands, fits the captured profile and updates each channel's variance estimates.
- [spectrum.vive](spectrum.vive) estimates the signal power and gain for each bin, tracks noise, applies masking and smoothing, and accumulates inverse-transform samples. FFmpeg's AVTX library supplies the real transforms.
- [frame.vive](frame.vive) coordinates the channel workers, capture commands, buffer ownership and status propagation. [output.vive](output.vive) advances the input and overlap buffers, links channel noise floors and selects the delayed input, denoised audio or removed noise.

Build both registered binaries using the pinned archive, then compare them from the repository root.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.afftdn.build stock --out /tmp/afftdn --archive ffmpeg.tar.gz
python3 -m avfilter.afftdn.build vive --out /tmp/afftdn --archive ffmpeg.tar.gz
python3 -m avfilter.afftdn.check /tmp/afftdn/stock/ffmpeg /tmp/afftdn/vive/ffmpeg --native
```

The public checks cover timing and bit-exact PCM for both formats. The native graphs exercise channel linking, profile capture, option changes, retained input buffers and EOF under all four floating-point rounding modes.
