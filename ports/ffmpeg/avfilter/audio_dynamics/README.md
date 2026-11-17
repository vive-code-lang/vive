# Audio compressor and gate

The FFmpeg registrations `acompressor` and `agate` use the input signal to drive their envelope. `sidechaincompress` and `sidechaingate` take a separate detector signal, which may have a different channel layout.

[`envelope.vive`](envelope.vive) computes the attack and release coefficients, threshold and knee, per-sample detector, Hermite gain and packed output. It retains the envelope across frames and option changes. The compressor recalculates its curve when FFmpeg accepts a runtime command. The gate uses the curve calculated at configuration and consults its live options while processing samples. The sidechain gate keeps tracking its detector while a timeline expression disables its output effect.

[`frames.vive`](frames.vive) manages two FIFO queues, sample counts, output timestamps and EOF delivery for the sidechain variants. A self-detected filter can edit a writable frame in place. When a caller retains the input, the filter allocates a replacement and copies the input properties. FFmpeg supplies the AVOptions, packed double format negotiation, frame storage, FIFOs and graph callbacks.

Build the pinned FFmpeg release and compare its public registrations from the repository root.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.audio_dynamics.build stock --out /tmp/audio-dynamics --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.audio_dynamics.build vive --out /tmp/audio-dynamics --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.audio_dynamics.check /tmp/audio-dynamics/stock/ffmpeg /tmp/audio-dynamics/vive/ffmpeg
```

The comparison covers PCM, frame timing, mismatched main and sidechain layouts, declined formats, writable and retained input, runtime commands, floating-point flags and directed rounding. Exercise allocation failures and upstream errors against the generated scheduler.

```sh
cc -I ports/ffmpeg/avfilter/audio_dynamics ports/ffmpeg/avfilter/audio_dynamics/check_frames.c \
   /tmp/audio-dynamics/link/libvive_audio_dynamics.a -o /tmp/audio-dynamics/check-frames
/tmp/audio-dynamics/check-frames
```
