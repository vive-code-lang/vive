# Shared input and stream discovery

The `format-demux` package replaces the implementation of FFmpeg 8.1.1's `libavformat/demux.c`. Format-specific readers still supply their ordinary `read_header`, `read_packet` and `read_close` callbacks. The shared layer decides when to call them, owns queued packets, and supplies the timestamps and stream parameters that callers see through libavformat.

| Stage | Surface source | Responsibility |
| --- | --- | --- |
| Open and identify | [open.vive](open.vive) | Apply input options, probe demuxer and decoder, parse ID3 metadata, run registered callbacks and unwind failed opens. |
| Receive a packet | [intake.vive](intake.vive), [clock.vive](clock.vive) | Handle retries and damaged packets, complete probing, update shared wrap references across streams and programs. |
| Parse and read | [read_parser.vive](read_parser.vive), [read.vive](read.vive) | Parse payloads, move side data and references, return queued packets, and generate missing presentation timestamps. |
| Compute packet fields | [fields.vive](fields.vive), [fields_queue.vive](fields_queue.vive) | Infer duration and decode delay, order PTS/DTS and update timestamps of previously buffered packets. |
| Discover streams | [discover.vive](discover.vive), [discover_packet.vive](discover_packet.vive) | Choose what to probe, track bytes and elapsed media time, handle new streams, and flush decoders on completion. |
| Read codec parameters | [codecinfo.vive](codecinfo.vive), [extradata.vive](extradata.vive) | Decode frames needed for metadata, obtain decoder extradata, and preserve container-level color fields. |
| Finish discovery | [rates.vive](rates.vive), [duration.vive](duration.vive), [chapters.vive](chapters.vive), [finish.vive](finish.vive) | Estimate frame rate and duration, infer chapter ends, publish parameters and release temporary state. |

The `*_host.h` files connect checked workers to FFmpeg structs, allocations, AVIO operations and callbacks. The ordinary package uses the same public function signatures, packet references and return codes as FFmpeg.

## Compare discovered streams

Use the [paired build paths](../../libraries.md#choose-the-build) with `format-demux` in the candidate. Set `SAMPLES` to the root of the [FATE sample tree](../../upstream/fate/README.md). From the Vive root, run

```sh
python3 ports/ffmpeg/avformat/demux/info_check.py "$STOCK" "$CHECKED" --samples "$SAMPLES" --out "$WORK/info"
```

The [client](info_check.py) compares streams, programs, chapters, options, codec metadata and the exact packet data returned after stream discovery. [clock_check.py](clock_check.py), [fields_check.py](fields_check.py) and [read_check.py](read_check.py) exercise packet queues, wraparound, decoder delay and parser behavior. The [seek consumer](../seek/media_check.py) compares subsequent public packets on both seekable files and pipes.
