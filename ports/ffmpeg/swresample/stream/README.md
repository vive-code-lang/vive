# libswresample stream control

The registered `swr_*` API uses checked Surface for initialization, buffered conversion, timestamp compensation and cleanup. The C adapter projects FFmpeg's private structures, borrows plane descriptors for one call, manages native allocations and calls the installed conversion, matrix and filter backends. The processing stages run in this order.

| Stage | Source | Responsibility |
|---|---|---|
| Context setup | [setup.vive](setup.vive), [lifetime.vive](lifetime.vive) | Select the working format and filter order, initialize layouts and converters, preserve the public cleanup and error sequence. |
| Input and output | [convert.vive](convert.vive), [planes.vive](planes.vive) | Drain older samples first, queue excess input, discard or inject samples, and address planar and packed channels. |
| Conversion stages | [pipeline.vive](pipeline.vive) | Choose the input, intermediate and output views, run format conversion, mixing and resampling, and manage dither-ring reads. |
| Filter input | [refill.vive](refill.vive) | Prime the filter, retain unconsumed input and submit one contiguous range at a time. Each call carries a logical sample count and the readable extent of the backing plane. |
| Clock | [time.vive](time.vive) | Report queued delay and output bounds, publish timestamps and choose hard or soft correction from the user's options. |

Apply [ffmpeg.patch](ffmpeg.patch) after the parent [libswresample patch](../ffmpeg.patch). The public ABI and the FFmpeg allocation, AVOption, channel-layout and third-party backend boundaries remain in the pinned library.

A one-tap filter can advance its sampling clock beyond the last input sample it read. The stream controller carries that offset to the next input block. Pinned x86 FFmpeg can use a negative residual as a copy length on 48 kHz to 8 kHz downsampling. Surface repays the offset before the next copy. Initialization also returns `EINVAL` for an S64P resampling filter before the native filter-bank constructor can assert. Ordinary S64P conversion remains available.

Run the independent public client against a configured stock build and a configured Surface build. It compares status, sample bytes, queue delays, output sizes, timestamp corrections, invalid options, and reinitialization. Separate clock trajectories exercise all four host rounding modes and a 1.92-billion-sample compensation window.

FFmpeg stores a compensation distance in a signed C `int`. The option `comp_duration` is measured in seconds, so the stock expression can overflow that integer conversion even for an accepted option value. For example, 2,147,483,647 seconds at 48 kHz exceeds the range. C leaves the conversion undefined. Surface uses the target’s explicit conversion instruction and calculates the correction from the resulting integer distance.

```sh
python3 ports/ffmpeg/swresample/stream/check.py \
  --stock "$WORK/stock" --vive "$WORK/vive" --source "$WORK/src-stock" --link "$WORK/link-vive"
```

The stream algorithms are ported from FFmpeg's libswresample, copyright 2011–2013 Michael Niedermayer, under LGPL-2.1-or-later. [Pinned implementation](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libswresample/swresample.c)
