# MPEG-4 video and copied PCM in one Matroska output

Vive selects the first video and audio streams of a Matroska input. It re-encodes the video to MPEG-4 Part 2 and copies mono 48 kHz PCM16 packets. Both streams drain to their own EOF. The decoder and encoder run on separate workers. When the consumer takes an audio packet, `PendingAudio` holds the packet together with the only writer that may consume it. The native adapter validates that writer and transfers the FFmpeg packet reference. The MPEG-4 codecs and Matroska container remain in FFmpeg. [Command and examples](../../../recode/av/README.md) · [Checked and native source costs](authoring/README.md)

Both timed releases used Core `07ba336`. They re-encoded limited-range video without a horizontal flip or range conversion and copied the audio packets. In the separate horizontal-flip study, the compiler emitted the C loop that traversed each row and called the checked scalar mapper. Both studies predate the ordinary checked-loop lowering introduced in `fc13a806`. [Horizontal-flip results](../hflip/README.md)

## Release with matching container duration

The `00f9b02` release copies the duration hints for the container and the two selected tracks into output-owned metadata before those input borrows end. FFmpeg can write the same early duration to stdout and the same final duration to a seekable file as the stock command. Both hosts checked a longer unselected track, a positive global override, invalid and zero global hints, and an untagged pipe. Neither program invented a duration for the untagged stream. The four profiles on each host produced the same 44 generated Vive C units as the initial two-stream release. [Physical header and media tests](00f9b02/macos/functional.md)

| Full command, `00f9b02` | Apple M5 Max, Vive/stock wall [95% CI] | Xeon 8573C, two physical cores, Vive/stock wall [IQR] |
|---|---:|---:|
| 48×32, 9 pictures | 1.026 [0.959, 1.113] | 0.876 [0.842, 0.888] |
| 320×192, 96 pictures | 1.055 [1.029, 1.086] | 0.983 [0.872, 1.001] |
| 640×360, 72 pictures | 1.029 [0.996, 1.051] | 1.013 [0.998, 1.032] |

Each cell is the median of 24 matched pairs. A ratio above one means Vive took more time. Stock and Vive had the same physical duration field and file length in the separate pre-timing captures on each host. Each host also matched all 258 pre-mux packet tuples, 177 decoded pictures and 322,008 PCM samples. The 144 timed processes per host used the same commands and wrote stdout to the null device. Measurements include startup, demuxing, decoding, copying audio, encoding, muxing and exit. The separate runs on the earlier build cannot isolate the cost of the duration change. [Mac raw timings](00f9b02/macos/benchmark.md) · [Linux raw timings](00f9b02/linux/README.md)

### Rebuild with ordinary source lowering

The timing table used Core `07ba336`. On Linux we rebuilt the same `00f9b02` application with the `fc13a80` compiler, runtime and standard library after Core removed its C algorithm replacements. In each build profile, 34 of 44 generated C files and 36 of 44 object files were byte-identical. Both checked A/V workers kept identical C and object code. The public executable grew by 96 bytes to 21,172,544 bytes, including 176 additional bytes of `.text`. [Per-profile code and size comparison](fc13a80/qualification.json) · [Core change](https://github.com/vive-code-lang/vive/commit/fc13a806f2e139e56b1dc24483f4a70fee47eedb)

The rebuilt public and diagnostic clients matched stock on the three original benchmark inputs and all eight duration fixtures on stdout and named files. The diagnostic client also matched 258 pre-mux packet records. Four cancellation and third-write refusal cases accounted for all ten handles and joined the decoder. Lean checked the same four packet-ownership theorems against the rebuilt Core. This rebuild qualified behavior and size. The wall times above remain attributed to `07ba336`. [Media qualification](00f9b02/linux/admit.py) · [Duration and fault checks](../../../recode/av/duration.py) · [Ownership proof](../../../../../core/design/protocol-obligations/PacketReceipt.lean)

## First two-stream release

The `b9d23b1` release matched same-host stock on all three asymmetric inputs, including an audio-first track that starts 73 ms late. The output had 45 decoded pictures, 38,149 independently authored audio samples and 56 packets in the same physical order as stock. Both Mac and Linux exercised refusal while audio was queued, a failing third mux write, and rejection of the wrong writer. The Mac’s partial file contained exactly the two packets committed before the refusal. [Stock inputs](f8902c0/README.md) · [Mac functional results](b9d23b1/macos/functional.md) · [Mac refusal probes](b9d23b1/macos/faults.md)

| Full command, `b9d23b1` | Apple M5 Max, Vive/stock elapsed | Xeon 8573C, two physical cores, Vive/stock elapsed |
|---|---:|---:|
| 48×32, 9 pictures | 1.082 | 0.889 |
| 320×192, 96 pictures | 1.045 | 0.999 |
| 640×360, 72 pictures | 1.023 | 1.021 |

Each cell is the median of 24 matched pairs. A ratio below one means Vive finished sooner. Each host measured 144 complete processes and compared all 258 packets, 177 pictures and 322,008 PCM samples before timing. The M5 report includes 95% bootstrap intervals, and the Linux report gives the middle half of the observed ratios. Both use the released, uninstrumented client and stock FFmpeg, with one thread requested per codec. [Mac observations and method](b9d23b1/macos/benchmark.md) · [Linux observations and method](b9d23b1/linux/README.md)

**Container duration differs on `b9d23b1`.** On stdout, stock encoded a Matroska Segment Info Duration of 375, 4,003 and 3,333 ms on the three benchmark fixtures. Vive omitted that field, and `ffprobe` returned no format duration. The seekable files had matching durations. The original timing table preserves that limitation. [Header bytes and stream/file comparison](b9d23b1/macos/bench-container-duration.json)
