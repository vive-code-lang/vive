# MPEG-4 video and copied PCM in one Matroska output

Vive selects the first video and audio streams of a Matroska input. It re-encodes the video to MPEG-4 Part 2 and copies mono 48 kHz PCM16 packets. Both streams drain to their own EOF. The decoder and encoder run on separate workers. When the consumer takes an audio packet, `PendingAudio` holds the packet together with the only writer that may consume it. The native adapter validates that writer and transfers the FFmpeg packet reference. The MPEG-4 codecs and Matroska container remain in FFmpeg. [Command and examples](../../../recode/av/README.md) · [Checked and native source costs](authoring/README.md)

The `b9d23b1` release matched same-host stock on all three asymmetric inputs, including an audio-first track that starts 73 ms late. The output had 45 decoded pictures, 38,149 independently authored audio samples and 56 packets in the same physical order as stock. Both Mac and Linux exercised refusal while audio was queued, a failing third mux write, and rejection of the wrong writer. The Mac’s partial file contained exactly the two packets committed before the refusal. [Stock inputs](f8902c0/README.md) · [Mac functional results](b9d23b1/macos/functional.md) · [Mac refusal probes](b9d23b1/macos/faults.md)

| Full command, `b9d23b1` | Apple M5 Max, Vive/stock elapsed | Xeon 8573C, two physical cores, Vive/stock elapsed |
|---|---:|---:|
| 48×32, 9 pictures | 1.082 | 0.889 |
| 320×192, 96 pictures | 1.045 | 0.999 |
| 640×360, 72 pictures | 1.023 | 1.021 |

Each cell is the median of 24 matched pairs. A ratio below one means Vive finished sooner. Each host measured 144 complete processes and compared all 258 packets, 177 pictures and 322,008 PCM samples before timing. The M5 report includes 95% bootstrap intervals, and the Linux report gives the middle half of the observed ratios. Both use the released, uninstrumented client and stock FFmpeg, with one thread requested per codec. [Mac observations and method](b9d23b1/macos/benchmark.md) · [Linux observations and method](b9d23b1/linux/README.md)

**Container duration differs on `b9d23b1`.** On stdout, stock encoded a Matroska Segment Info Duration of 375, 4,003 and 3,333 ms on the three benchmark fixtures. Vive omitted that field, and `ffprobe` returned no format duration. The seekable files had matching durations. The timing table preserves that limitation. [Header bytes and stream/file comparison](b9d23b1/macos/bench-container-duration.json)
