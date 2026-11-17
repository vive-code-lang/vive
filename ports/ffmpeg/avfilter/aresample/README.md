# Audio resampling filter

FFmpeg inserts `aresample` when audio links need different formats, layouts
or sample rates. The same filter can be selected explicitly to configure
dithering, timestamp compensation, rematrixing and other libswresample
options.

[config.vive](config.vive) negotiates input and output capabilities, selects
the downmix parameters from link side data and computes the output/input
sample-rate ratio. [frame.vive](frame.vive) owns consumed and allocated
frames. It accounts for buffered samples, converts timestamps using the
resampler's clock, removes channel-dependent metadata after a layout change,
and drains the remaining audio at end of stream.

The [adapter](adapter.h) hands these workers FFmpeg frame and format
references and calls the public SWR API. Enabling `--enable-libvive-swr`
also selects the checked [resampling engine](../../swresample/README.md).

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.aresample.build stock --out /tmp/aresample --archive ffmpeg.tar.gz
python3 -m avfilter.aresample.build vive --out /tmp/aresample --archive ffmpeg.tar.gz
python3 -m avfilter.aresample.check /tmp/aresample/stock/ffmpeg /tmp/aresample/vive/ffmpeg
python3 -m avfilter.aresample.check_api /tmp/aresample/stock/ffmpeg /tmp/aresample/vive/ffmpeg
```
