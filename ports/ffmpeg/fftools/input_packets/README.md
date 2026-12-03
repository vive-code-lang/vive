# Input packets and timestamps

Ten checked procedures drive FFmpeg 8.1.1's demux packet clock, loop seeking,
read-rate pacing, scheduler send/EOF behavior, program discard selection,
and packet allocation for the demux thread.

The timestamp module applies wrap correction, offsets, scaling, loop duration
and discontinuity handling in their upstream order. It predicts DTS using the
audio frame size, forced video rate, packet duration or parser field count.
The pacing module applies the initial burst, records lag and chooses whether
to sleep at the ordinary or catch-up rate.

The adapters operate on AVPacket and AVFormat objects, call FFmpeg's rational
rescaling, preserve the native floating-point conversions, and invoke the
clock, sleep, seek, log and scheduler APIs. The separate
`ffmpeg_demux_timestamps` package supplies the discontinuity detector.

Follow the [command test setup](../README.md#prepare-command-tests) to set `STOCK` and `WORK`.

```sh
CHECKED="$WORK/input_packets"
python3 ports/ffmpeg/fftools/qualify.py --stock-build "$STOCK" --out "$CHECKED" \
  ffmpeg_demux ffmpeg_demux_setup ffmpeg_demux_timestamps ffmpeg_input_open ffmpeg_input_packets ffmpeg_input_streams
python3 ports/ffmpeg/fftools/input_packets/check.py "$STOCK/ffmpeg" "$CHECKED/ffmpeg" --full
python3 ports/ffmpeg/fftools/input_packets/check_native.py "$STOCK" "$CHECKED"
```

The CLI check compares all three demux timestamp log stages and byte output
for regular, delayed, looped, rate-limited and discontinuous inputs. The
native fixture controls the clock and scheduler so it can check exact sleeps,
the 300 ms lag threshold, wrap boundaries, recording limits, failed seeks,
and partial packet allocation without timing assumptions.
