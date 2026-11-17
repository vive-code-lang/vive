# SBR high-frequency assembly

The floating- and fixed-point AAC decoders call the same Surface algorithm to
assemble reconstructed high frequencies. It carries gain and noise history
across frames, smooths ordinary envelopes over five QMF slots, and adds the
sinusoid directly during an attack. The noise index wraps after 512 values and
the sinusoid cycles through four phases. FFmpeg supplies its selected gain and
noise DSP functions. [Assembly](assemble.vive)

The fixed-point path rounds its mantissa according to the stored exponent. It
checks both members of a pair before writing either. An oversized amplitude
reports the original diagnostic and leaves the channel indices at frame entry.
Earlier QMF writes and the prepared history stay visible. [Fixed-point arithmetic](fixed.vive)

Run the checks with the pristine FFmpeg 8.1.1 build, the checked build, its SBR
archive, and the FATE sample directory. The public decoder comparisons use
native float32 and int32 PCM. The samples include single-rate and dual-rate SBR,
surround, and parametric stereo.

```sh
python3 ports/ffmpeg/aac/sbr/numerics/assembly/tests/check.py "$stock" "$checked" "$link/libvive_aac_sbr.a" "$samples"
```
