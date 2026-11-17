# FFmpeg command decoder

The FFmpeg 8.1.1 command calls 30 checked Surface procedures from
`fftools/ffmpeg_dec.o`. Decoder registration, packet and frame ownership,
and the public C interfaces retain FFmpeg's native data structures.

| Source | Checked behavior |
| --- | --- |
| `setup.vive` | Allocate and release decoders, apply decoder options, initialize codec contexts, select loopback streams, and bind filter inputs. |
| `worker.vive` | Receive scheduler packets, open loopback decoders on their first encoded packet, submit and drain codec work, record decode latency, route frames by view mask, flush, and report EOF and error rates. |
| `timestamps.vive` | Track changing audio sample rates, recover missing PTS, estimate video duration, apply SAR and cropping, and transfer hardware frames. |
| `subtitles.vive` | Copy and move subtitle rectangles and palettes, reconcile subtitle durations, dispatch heartbeats, and decode or flush subtitle packets. |
| `views.vive` | Match requested views to decoder outputs, select usable hardware devices and pixel formats, and attach output masks to allocated frames. |

Native adapter functions access FFmpeg fields and call codec, frame, packet,
scheduler, timestamp, AVOption, device, allocator, logging and OS APIs. The
existing launch interface and decoder callbacks remain available to other
command components.

From the repository root, set `stock` to a configured stock FFmpeg build
directory and `out` to a scratch directory, then run the following commands.

```sh
python3 ports/ffmpeg/fftools/qualify.py --stock-build "$stock" --out "$out" ffmpeg_decode
python3 ports/ffmpeg/fftools/decode/check.py "$stock/ffmpeg" "$out/ffmpeg"
python3 ports/ffmpeg/fftools/decode/check_state.py "$stock" "$out"
```

The command checks compare output bytes, per-decoder timestamps, and exit
status across 12 jobs and 54 decoder timestamp observations. They exercise
raw and delayed MPEG-4 encoder loopback,
stream looping, damaged input, missing selections, and the error-rate cutoff.
The state fixture calls the real decoder implementation to compare audio and
video timestamps, subtitle ownership and allocation refusal, view-to-output
mappings, and device selection. The device cases supply a controlled registry
and initialization callbacks. Physical hardware decoding remains untested.
The decoder and filtergraph also passed all 12 command cases when linked into
the same executable. Increasing the checked forced-input duration by one tick
failed the video timing comparison. [Qualification receipt](qualification.json)
