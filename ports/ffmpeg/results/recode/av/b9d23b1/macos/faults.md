# Two-stream Mac refusal checks

The registered diagnostic and ASan/UBSan commands each refused the third mux write in three fixtures. In all six files, FFprobe found exactly the two PCM packets whose writes succeeded. Their payload bytes, flags and packet clocks matched the corresponding stock packets both with normal timestamp filling and with `+nofillin`. The rejected packet was absent. Each command exited 1, paired all ten native owners with their releases, attempted one trailer and joined the decoder worker. [Normalized results and per-packet CRCs](faults.json) · [Full functional results and capture provenance](functional.md)

| Fixture | First two successful PCM PTS (ms) | Rejected third packet (stream, PTS, DTS, duration in ms) | Rejected bytes | PCM bytes in output | File bytes |
| --- | --- | --- | ---: | ---: | ---: |
| Audio ends first | 0, 85 | Video, 0, −42, 42 | 206 | 10,978 | 11,747 |
| Video ends first | 0, 85 | Audio, 171, 171, 85 | 8,192 | 16,384 | 17,154 |
| Audio starts 73 ms late | 73, 158 | Audio, 244, 244, 85 | 8,192 | 16,384 | 17,154 |

The tracer records the intended stream, clock, size and data pointer immediately before the fault changes the packet's stream index to 2. Matroska reported the invalid index. The rejection hook, empty-shell check and `write error −22` all named the same live output `AVPacket`. The PCM data pointer also matched at demux, queue offer, queue receive and mux submission. For the rejected video packet, the encoder receive and mux call used the same shell and its timestamps rescaled to 0/−42 ms. The instrumented commands made no further write and sent no encoder flush. Both encoder and decoder returned failure.

For all six full-queue cancellations, the slot held the first 8,192-byte PCM packet. The producer's first decoded video frame, at PTS 0, was waiting to enter the slot. After cancellation, the consumer dropped the original audio payload and the producer received its original video descriptor back. Both were unreferenced once and later released. The encoder submitted no packets. Every resulting 740-byte Matroska file contained the EBML/Segment headers and no Cluster ID. FFprobe returned 1 with no packets in both clock views.

The first three submissions matched the global stock pre-mux trace in every fault case. In the complete offset-audio control, stock submitted the final PCM packet at PTS 329 ms fourth. Vive submitted it sixth, after two video packets. Both commands published the same ordered container packets, including compressed bytes and both timestamp views. The other complete fixtures also matched stock's global submission order. [Frozen Mac stock controls](../../f8902c0/macos-stock.json)

## Replay

Use application `b9d23b1`, Core compiler `07ba336` and matched FFmpeg 8.1.1. Run the published custody harness for both diagnostic builds against the unchanged `f8902c0` stock corpus. The recorder captures each child command, exit code and raw stderr. Keep the two work directories under `diagnostic/custody` and `diagnostic-sanitized/custody` and their sibling `*-custody-journal` directories. The command, recorder and relative layout are documented with the functional run. [Command records](command-records.tar.gz) · [Functional replay](functional.md)

```sh
python3 ports/ffmpeg/results/recode/av/b9d23b1/macos/faults.py \
  --run "$AV_RUN" --stock-corpus "$STOCK_CORPUS" \
  --ffprobe "$STOCK_BUILD/ffprobe" --report /tmp/vive-av-faults.json
```

The checker also accepts the portable runtime capture. After extracting it, set `AV_RUN` to its `work/` directory and `STOCK_CORPUS` to its `stock/` directory. Leave the enclosed `command-records.tar.gz` and `qualification.json` in their original location next to `work/`. The checker only reads the recorded command and media files. Thirteen mutations of real evidence were rejected, including a substituted packet or dropped frame, changed clock or errno, a post-refusal write or flush, a missing release or decoder join, and one changed nibble in a published PCM payload. The JSON names each control and the check that caught it. [Independent checker](faults.py)
