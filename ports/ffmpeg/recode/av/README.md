# MPEG-4 video and PCM audio in one Matroska output

This profile selects the first video and audio tracks of one Matroska input. It re-encodes progressive, limited-range YUV420P video to MPEG-4 with two B pictures and copies mono 48 kHz PCM16 packets unchanged. Both streams run to their own end. The shorter stream cannot terminate the longer one. The initial profile uses natural EOF and a video timeline starting at zero.

Start with the [linked client setup](../../transcode/README.md#build-a-linked-client), then build this two-worker variant from the repository root.

```sh
python3 ports/ffmpeg/build.py --parallel-recode --ffmpeg-build "$FFMPEG_BUILD" --out "$WORK/app"
APP="$WORK/app/vive-ffmpeg"
```

The decoder transfers pictures and PCM packet references through the same capacity-one channel. On receipt of PCM, the checked `PendingAudio` value holds the exact writer and packet. Its write consumes the packet and restores that writer on success and refusal. The native adapter checks the receiving job’s writer, moves FFmpeg references and wakes blocked workers on cancellation. The [checked Matroska writer](../../mkv_mux/README.md) orders the two independently timed streams. [Checked workers](../parallel.vive) · [Writer ownership](../../encode/codec.vive) · [Native channel](../parallel.c)

```sh
"$APP" -threads:v 1 -f matroska -i input.mkv -map 0:v:0 -map 0:a:0 \
  -c:v mpeg4 -bf 2 -g 12 -q:v 3 -threads:v 1 -c:a copy -f matroska output.mkv
```

For custody and fault checks, build a second executable with `--recode-test-hooks`. The stock oracle uses FFmpeg 8.1.1. It creates three asymmetric inputs, compares copied PCM against the original authored samples and saves both the filled and unfilled packet clocks. The input whose audio starts 73 ms late also places audio at index zero. Each output maps video first. The two-stream comparison checks ordered packet payloads, clocks, stream parameters, decoded video, picture types and decoded PCM. [Stock observations](stock.json) · [Oracle and replay](check.py)

```sh
python3 ports/ffmpeg/build.py --ffmpeg-build "$FFMPEG_BUILD" --out "$WORK/av-hooks" --parallel-recode --recode-test-hooks
DIAGNOSTIC="$WORK/av-hooks/vive-ffmpeg"
python3 ports/ffmpeg/recode/av/check.py --stock-build "$STOCK" --work "$WORK/av/stock"
python3 ports/ffmpeg/recode/av/check.py --stock-build "$STOCK" --app "$APP" --work "$WORK/av/checked"
python3 ports/ffmpeg/recode/av/custody.py --stock-build "$STOCK" --app "$DIAGNOSTIC" \
  --corpus "$WORK/av/stock" --work "$WORK/av/custody"
```

| Stock case | Video pictures | PCM samples | Output packets |
| --- | ---: | ---: | ---: |
| Audio ends first | 29 | 5,489 | 31 |
| Video ends first | 4 | 20,113 | 9 |
| Audio starts 73 ms late | 12 | 12,547 | 16 |

The fault cases hold the receiver until a sender blocks on a full slot, or refuse the third packet write after two successes. The checker compares packet addresses across demux, transfer and mux, accounts for every acquired handle and requires both worker exits and the decoder join. It also checks both streams’ pre-mux timestamp, duration and byte-count sequences on success. PCM is copied and has no audio codec to flush. The decoder, encoder and Matroska muxer still drain. [Custody and clock replay](custody.py)

### Matroska duration

A reader of stdout cannot seek back to a completed trailer. Before opening the destination, the adapter copies the input’s global `DURATION` tag and the tags on the selected video and audio tracks into the output. The checked writer uses a valid positive global hint first, then the largest usable selected-track hint, matching stock. [Duration parser](../../mkv_mux/duration.vive) An untagged input pipe leaves the stdout header duration absent. On a named file the muxer can seek back and record the final value, which can differ from the early hint by a millisecond.

The initial two-stream release `b9d23b1` omitted that field on stdout. Its timed clips matched stock’s packets, clocks, pixels and samples but were each 11 bytes shorter. The duration checker reads the physical Segment Info, reopens each output with ffprobe and compares packets and decoded media across both transports. It includes valid and invalid global hints, an unselected longer track, untagged stdin and output failure. [Duration replay](duration.py)

```sh
python3 ports/ffmpeg/recode/av/duration.py --stock-build "$STOCK" --app "$DIAGNOSTIC" \
  --corpus "$WORK/av/stock" --work "$WORK/av/duration" --faults
```

## What the type system guarantees

The writer is part of the pending packet. A caller cannot substitute another live writer, write the packet twice or extract its native handle outside the defining module. For arbitrary payload values and slot indices, Lean proves that the interpreter moves both values into the record, clears both source slots and leaves all other slots intact. Unpacking restores the complete frame and allocator state. Run `lake env lean design/protocol-obligations/PacketReceipt.lean` from `core/`. The proof covers the checked Core instructions. The native adapter establishes the writer identity, moves the actual FFmpeg references and joins the decoder. [Lean proof](../../../../core/design/protocol-obligations/PacketReceipt.lean) · [Compiler refusals](../parallel_custody_check.py)

## Linked size on Linux

| Public two-worker executable | File bytes | ELF `.text` bytes |
| --- | ---: | ---: |
| Before horizontal flip, `5845041` | 21,167,936 | 14,772,906 |
| Horizontal flip, `9e5bd7e` | 21,168,080 | 14,773,674 |
| Parent of two-stream recoding, `3c591e1` | 21,168,080 | 14,773,674 |
| Two-stream recoding, `b9d23b1` | 21,172,408 | 14,775,402 |
| With Matroska duration on stdout, `00f9b02` | 21,172,448 | 14,775,578 |

The corrected two-stream command added 1,904 bytes of executable `.text` and 4,368 bytes to the linked file over its video-only parent. The duration fix accounts for 176 and 40 of those bytes respectively. All measurements use unstripped x86-64 Linux executables, the same `07ba336` Core compiler, Clang 18.1.3 and the same FFmpeg 8.1.1 library build. Each input came from the named Git revision. Use `wc -c` for the complete file and `size -A` for the `.text` section. The absolute sizes include the linked FFmpeg libraries and other supported CLI paths.
