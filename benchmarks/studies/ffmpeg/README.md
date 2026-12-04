# Measure FFmpeg through its public interfaces

Use a product study to see whether a change to a codec or filter affects its caller. Start from the repository root with `./benchmarks/bench study --area ffmpeg`. For a smaller comparison around an individual operation, use `./benchmarks/bench list --area ffmpeg`. [Native suite](../../README.md) · [Port guide](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/README.md)

| Operation | Maintained study | What gets checked before timing |
| --- | --- | --- |
| Encode a block of PCM samples | [FLAC frame planner](flac_planner/README.md) | Two independent decoders recover the input, and the three checked planners produce identical streams. |
| Project and encode a video | [V360 and MPEG-4](#v360-projection-and-mpeg-4-encoding) | The entire MPEG-4 output matches stock under the same CPU dispatch setting. |
| Apply a filter to a loaded HD frame | [Sobel graph](sobel_graphs/README.md) | Each implementation matches the retained stock frame pixel for pixel. |

FLAC and Sobel prepare native clients against pinned sources and time operations inside those clients. V360 launches the FFmpeg executables you supply and reports both the internal transcode and the whole process. The guides identify the revisions used for each comparison. Pass `-- --help` after a study ID to inspect its options.

## V360 projection and MPEG-4 encoding

Supply matching stock and Vive-enabled FFmpeg 8.1.1 builds and the FATE `h264/crew_cif.nal` sample. Stock decodes the sample once into 300 raw YUV420P frames at 352×288. Each product projects the same frames to 320×240 with linear interpolation and encodes them with two B pictures. Filtering and encoding each use one worker. The driver compares all output bytes with stock separately for each dispatch setting. [Command construction](registered.py) · [Recorded M5 and Xeon comparison](../../results/2026-11-22-cpu/README.md)

Replace the three input paths below. The driver creates `$work/run` and writes the inputs, outputs and `report.json` there.

```sh
work=$(mktemp -d)
./benchmarks/bench study ffmpeg-v360-mpeg4 -- --warmups 1 --rounds 6 \
  --input crew=/path/to/fate/samples/h264/crew_cif.nal \
  --arm stock=/path/to/stock/ffmpeg --arm checked=/path/to/registered/ffmpeg \
  --artifacts "$work/run"
```

By default the driver runs `native` with FFmpeg's automatic CPU dispatch and `portable` with `-cpuflags 0`. Clang still selects instructions within a compiled worker. Use `--job native` or `--job portable` to select just one. Add `--arm before=/path/to/previous/ffmpeg` to run an earlier registered build alongside the others.

In `jobs[].samples[]`, `operation_ns` and `operation_cpu_ns` come from FFmpeg's `-benchmark` report at millisecond precision. They cover graph setup, reading the raw input, projection, encoding, output and flush. The outer process measurements include launch and exit. Compare the same metric within one dispatch setting. [Measurement driver](run.py)

Add `--rss-control` to repeat the memory observation from a small native launcher after timing. This requires a C compiler. Compare `jobs[].native_peak_rss_bytes` with the Python launcher's `max_rss_bytes` observations. On Linux, memory inherited from the launcher can raise the peak seen for a small child process. [Recorded launcher comparison](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/benchmarks/studies/ffmpeg/README.md)

## Product preparation

The original product studies pinned FFmpeg to `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The V360 driver looks for prepared products under the primary clone's `.research-cache/ffmpeg` by default. Use `--cache DIR` or `VIVE_FFMPEG_CACHE` to change that location, or pass explicit binary and input paths as above. The [FLAC](flac_planner/README.md) and [Sobel](sobel_graphs/README.md) guides explain how to build their respective clients.

## Rebuild archived products from a public clone

For an earlier profile, use `./benchmarks/bench coverage QUERY --details` to identify the source and follow the recorded build and replay recipe in its checkout. Some products need a particular compiler, captured media and a matching FFmpeg SDK. The earlier guide maps each product to its exporter and works through the D-Cinema example. [Preparation and media inventory](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/benchmarks/studies/ffmpeg/README.md#rebuild-archived-products-from-a-public-clone) · [Original suite](../../README.md#historical-performance-evidence)

## Retained qualification

The historical FFmpeg and packet-product reports contain 466 timed child processes across two hosts. Each report records the actual product, job, unit, arguments and affinity. Restore the `studies` artifact group with `python3 scripts/artifacts.py restore studies` for the raw observations. [Artifact catalog](../../../docs/artifacts/README.md) · [Packet-product sources](packet_products/README.md) · [Qualification summary](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/benchmarks/studies/ffmpeg/README.md#retained-qualification)
