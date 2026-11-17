# De-essing

FFmpeg's `deesser` attenuates sibilant audio. The [Surface worker](deesser.vive)
computes the rate-dependent coefficients, estimates the change in successive
sample slopes, and applies two alternating IIR and attenuation histories.
Each channel keeps six binary64 values. After every sample the updated and
waiting histories swap roles, so the next frame resumes at the correct bank
even when the previous frame had an odd length.

Input, output and removed-signal modes use the same filter state. Timeline
bypass emits the original samples in output mode while continuing to update
history. The filter uses the [amplitude frame dispatcher](../amplitude/frame.vive)
to reuse writable input or allocate a separate output for shared input.
FFmpeg manages real frames and channel storage. The native math boundary is
the platform's `pow`.

Build the registered variants from the pinned FFmpeg 8.1.1 archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.amplitude.build stock --out /tmp/deesser --archive ffmpeg.tar.gz
python3 -m avfilter.amplitude.build vive --out /tmp/deesser --archive ffmpeg.tar.gz
python3 -m avfilter.deesser.check /tmp/deesser/stock/ffmpeg /tmp/deesser/vive/ffmpeg
```

The differential covers all three modes, rates on both sides of 44.1 kHz,
odd, even and single-sample frames, ten-channel audio, nonfinite samples,
option refusal and timeline bypass. It checks that the removed signal equals
the input minus the filtered output. The port retains Chris Johnson's
[original MIT license](LICENSE).
