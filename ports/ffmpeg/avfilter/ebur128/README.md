# EBU R128 loudness scanner

FFmpeg's `ebur128` passes audio through while measuring loudness in 400 ms and
3 s windows. Every 100 ms it updates integrated loudness and loudness range.
It can attach metadata to audio frames, track sample or oversampled true
peaks, or produce a second output with a scrolling RGB24 meter.

- [coefficients.vive](coefficients.vive) computes the two K-weighting biquads for the input rate. [channels.vive](channels.vive) applies them to each channel and updates the two energy windows. [dsp.vive](dsp.vive) advances the rings, measures peaks, and preserves the arithmetic ordering of FFmpeg's selected x86 AVX worker.
- [integration.vive](integration.vive) weights the channel energies and maintains the two gated histograms. Both use the same 8,001-bin calibration table. Integrated loudness and the 10th/95th percentile range read the surviving bins.
- [frame.vive](frame.vive) owns the input cursor and both outputs. It retains the input while emitting each 100 ms video frame, then passes the same audio to the audio link. [config.vive](config.vive) selects link formats, channel weights and optional peak buffers.
- [video.vive](video.vive) renders the meter, glyphs and scrolling graph. [report.vive](report.vive) selects and converts the values used in metadata, tick logs and the shutdown summary.

The adapters own FFmpeg frame, allocator, channel-layout, font, dictionary and
logging calls. True-peak scanning uses libswresample to produce 192 kHz audio
before the checked peak worker examines it.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.ebur128.build stock --out /tmp/ebur128 --archive ffmpeg.tar.gz
python3 -m avfilter.ebur128.build vive --out /tmp/ebur128 --archive ffmpeg.tar.gz
python3 -m avfilter.ebur128.check /tmp/ebur128/stock/ffmpeg /tmp/ebur128/vive/ffmpeg
python3 -m avfilter.ebur128.check_audio_api /tmp/ebur128/stock/ffmpeg /tmp/ebur128/vive/ffmpeg
python3 -m avfilter.ebur128.check_video /tmp/ebur128/stock/ffmpeg /tmp/ebur128/vive/ffmpeg --native
```
