# Two-stream Matroska stock controls on macOS and Linux

Both hosts ran the FFmpeg 8.1.1 stock fixture at `f8902c094fb1878f010ca38cefe4c586c2fddf7d`. The fixture encodes MPEG-4 video and copies a mono 48 kHz PCM16 track. Each host independently decoded its output and compared the PCM to the authored samples. [Fixture and command](../../../../recode/av/README.md) · [Mac observations](macos-stock.json) · [Linux observations](../../../../recode/av/stock.json)

| Case | Video pictures | PCM samples | Output packets | Video packets that differed in size between hosts |
|---|---:|---:|---:|---:|
| Audio ends first | 29 | 5,489 | 31 | 5 |
| Video ends first | 4 | 20,113 | 9 | 1 |
| Audio starts 73 ms late | 12 | 12,547 | 16 | 3 |

Across all 56 packets, the stream indices, ordering, flags, PTS, DTS and durations matched between hosts in both the filled and unfilled timestamp probes. Nine compressed video packets differed in size. The candidate therefore needs a stock comparison on its own host for compressed-byte equality. These observations cover stock only.
