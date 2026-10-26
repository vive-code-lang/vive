# MPEG-4 video and PCM audio in one Matroska output

This profile selects the first video and audio tracks of one Matroska input. It re-encodes progressive, limited-range YUV420P video to MPEG-4 with two B pictures and copies mono 48 kHz PCM16 packets unchanged. Both streams run to their own end. The shorter stream cannot terminate the longer one. The initial profile uses natural EOF and a video timeline starting at zero.

Build with `--parallel-recode`. The decoder transfers pictures and PCM packet references through the same capacity-one channel. On receipt of PCM, the checked `PendingAudio` value holds the exact writer and packet. Its write consumes the packet and restores that writer on success and refusal. The native adapter checks the receiving job’s writer, moves FFmpeg references and wakes blocked workers on cancellation. The muxer orders the two independently timed streams. [Checked workers](../parallel.vive) · [Writer ownership](../../encode/codec.vive) · [Native channel](../parallel.c)

```sh
vive-ffmpeg -threads:v 1 -f matroska -i input.mkv -map 0:v:0 -map 0:a:0 \
  -c:v mpeg4 -bf 2 -g 12 -q:v 3 -threads:v 1 -c:a copy -f matroska output.mkv
```

The stock oracle uses FFmpeg 8.1.1. It creates three asymmetric inputs, compares copied PCM against the original authored samples and saves both the filled and unfilled packet clocks. The input whose audio starts 73 ms late also places audio at index zero. Each output maps video first. The two-stream comparison checks ordered packet payloads, clocks, stream parameters, decoded video, picture types and decoded PCM. [Stock observations](stock.json) · [Oracle and replay](check.py)

```sh
python3 ports/ffmpeg/recode/av/check.py --stock-build "$STOCK" --work "$SCRATCH/stock"
python3 ports/ffmpeg/recode/av/check.py --stock-build "$STOCK" --app "$APP" --work "$SCRATCH/checked"
python3 ports/ffmpeg/recode/av/custody.py --stock-build "$STOCK" --app "$DIAGNOSTIC" \
  --corpus "$SCRATCH/stock" --work "$SCRATCH/custody"
```

| Stock case | Video pictures | PCM samples | Output packets |
| --- | ---: | ---: | ---: |
| Audio ends first | 29 | 5,489 | 31 |
| Video ends first | 4 | 20,113 | 9 |
| Audio starts 73 ms late | 12 | 12,547 | 16 |

The fault cases hold the receiver until a sender blocks on a full slot, or refuse the third packet write after two successes. The checker compares packet addresses across demux, transfer and mux, accounts for every acquired handle and requires both worker exits and the decoder join. It also checks both streams’ pre-mux timestamp, duration and byte-count sequences on success. PCM is copied and has no audio codec to flush. The decoder, encoder and Matroska muxer still drain. [Custody and clock replay](custody.py)
