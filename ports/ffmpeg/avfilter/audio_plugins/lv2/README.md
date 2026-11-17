# LV2 plugin host

FFmpeg’s registered `lv2` filter runs a Lilv plugin as an audio effect or
source. The original `--enable-lv2` configure switch requests the Lilv SDK.
`--enable-libvive-lv2-host` selects the checked implementation when FFmpeg
builds the filter. The optional checked archive can also be built and linked
on machines without Lilv.

[setup.vive](setup.vive) discovers the plugin, configures its ports and
controls, advertises the five supported features, activates the instance
and tears it down. [ports.vive](ports.vive) connects audio planes, scalar
controls and atom buffers on every run. As in FFmpeg 8.1.1, a CV-only port
does not count as an audio channel. Atom inputs receive an empty sequence,
and atom outputs receive a 9,624-byte chunk. The native adapter supplies
Lilv’s opaque nodes and instances, LV2 callbacks and FFmpeg buffers. It
reserves a terminating null slot for the feature array.

[controls.vive](controls.vive) handles range help, initial assignments and
runtime commands. It preserves the order of repeated assignments, FFmpeg’s
unknown-symbol warning and the original `atof` conversion. [uris.vive](uris.vive)
assigns stable one-based URIDs and preserves the existing table on allocation
failure. [frames.vive](frames.vive) selects writable or separate output frames,
runs the plugin and transfers frame ownership. The [shared plugin host](../host.vive)
negotiates planar float layouts and advances a generator in whole blocks.
Input plugins requesting any of the three block-length features receive
4,096-sample input blocks and FFmpeg’s final partial block.

Build and qualify from the repository root with `lilv-0` and `lv2` visible
to `pkg-config`.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.audio_plugins.lv2.build stock --out /tmp/lv2 --archive ffmpeg.tar.gz
python3 -m avfilter.audio_plugins.lv2.build vive --out /tmp/lv2 --archive ffmpeg.tar.gz
python3 -m avfilter.audio_plugins.lv2.check /tmp/lv2/stock/ffmpeg /tmp/lv2/vive/ffmpeg --work /tmp/lv2/verify
python3 -m avfilter.audio_plugins.lv2.trace /tmp/lv2/vive --work /tmp/lv2/trace
cc -std=c11 -I/tmp/lv2/link ports/ffmpeg/avfilter/audio_plugins/lv2/host_test.c /tmp/lv2/link/libvive_lv2_host.a -o /tmp/lv2/host-test
/tmp/lv2/host-test
```

The comparison builds a real LV2 bundle and observes its discovery, port
connections, buffer aliases, block sizes and lifecycle through both FFmpeg
binaries. Pass `--upstream-lv2 /path/to/lv2` to also compile and exercise the
upstream `eg-amp` example at three gain settings. The trace builds a separate
instrumented FFmpeg link and checks that every selected root runs on a
source-to-effect graph. [Qualification receipt](qualification.json)
