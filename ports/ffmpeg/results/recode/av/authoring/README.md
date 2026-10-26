# Two-stream recode source and ownership

Application `b9d23b1eea1487a30895d9713829ff247cdb302d` adds **702 `o200k_base` / 700 `cl100k_base` tokens of checked code** over its direct parent `3c591e1cf2491e70331ba884e8ab30452a9e63e4`. Native adapters and command wiring add **1,595 / 1,579**. The 13-file diff changes three existing checked modules and adds one verification script. The compiler, build configuration and FFmpeg library source have zero delta. [Per-file counts](source-cost.json)

| Source category | Net bytes | Net `o200k_base` | Net `cl100k_base` |
| --- | ---: | ---: | ---: |
| Three checked FFmpeg modules | 2,833 | 702 | 700 |
| Native adapters and headers | 4,822 | 1,310 | 1,300 |
| Native CLI option parsing and usage | 936 | 285 | 279 |
| Verification and diagnostic trace checkers | 8,375 | 2,215 | 2,199 |
| Documentation | 1,516 | 382 | 382 |

The producer’s existing module adds `par_gate_route`. The encoder’s existing module adds `par_gate_take_audio`, `enc_write_audio` and the `PendingAudio` resource. The worker module adds `par_route` and `par_take_audio` and modifies `par_decode_feed` and `par_consume`. The other 74 procedure bodies in those three modules are byte-identical to the parent. Four private trusted foreign declarations connect the new code to native stream selection, offer, take and write operations.

Counting the three changed modules plus the unchanged `recode/stages.vive` once gives 40,009 bytes and 10,235 / 10,228 tokens, up from 37,176 bytes and 9,533 / 9,528. Following named checked calls from the two worker entries reaches the five new bodies, the two modified bodies and 69 unchanged ones. A static call can be conditional. Source counts include comments and whitespace. [Counter and procedure inventory](count.py)

The native totals include the new audio reference and pre-mux trace definitions, declarations and call sites. Those source chunks are 903 bytes and 268 / 263 standalone tokens. Removing them before counting the native and CLI net would give 4,855 bytes and 1,328 / 1,317 tokens. The JSON records the exact source ranges. Whole-file net tokens and separately tokenized line chunks can differ at edit boundaries.

## Who owns the packet and writer

| Step | Checked ownership | Native responsibility |
| --- | --- | --- |
| Route a non-video packet | `par_gate_route` returns an `EmptyPacket` on either exit. It discards unselected packets. If an audio offer refuses, it rebuilds the still-live packet handle and releases its reference. | `vp_is_audio` selects the registered audio index. Under the queue lock, `vp_offer_audio` moves the reference into the single cell on acceptance and leaves the producer’s packet intact on refusal. [Producer](https://github.com/vive-code-lang/vive/blob/b9d23b1eea1487a30895d9713829ff247cdb302d/ports/ffmpeg/transcode/media.vive#L319-L342) · [Native offer](https://github.com/vive-code-lang/vive/blob/b9d23b1eea1487a30895d9713829ff247cdb302d/ports/ffmpeg/recode/parallel.c#L244-L263) |
| Take queued audio | The receiver reacts to audio-ready reason 4. `par_gate_take_audio` consumes its writer and empty shell into `PendingAudio` on success. A refusal restores both originals. | `vp_take_audio` requires the encoder’s thread-local job, equality with the output registered at header creation, an audio-tagged cell and no cancellation. It moves the reference to the receiver’s packet shell before clearing the cell. [Consumer loop](https://github.com/vive-code-lang/vive/blob/b9d23b1eea1487a30895d9713829ff247cdb302d/ports/ffmpeg/recode/parallel.vive#L291-L317) · [Native take](https://github.com/vive-code-lang/vive/blob/b9d23b1eea1487a30895d9713829ff247cdb302d/ports/ffmpeg/recode/parallel.c#L296-L323) |
| Write or refuse | `PendingAudio` contains an `EncodeWriter` and the packet handle. `enc_write_audio` takes only this value as input. Both exits consume it and return the captured writer and an empty packet shell. The caller can name a vacant result slot, which receives the captured writer. Supplying a second live writer in that slot or writing the ticket twice is rejected. | The private leaf calls `ve_write_audio` for output stream 1. It rescales the packet clock and calls `av_interleaved_write_frame`, whose API returns a blank packet even on error. [Writer binding](https://github.com/vive-code-lang/vive/blob/b9d23b1eea1487a30895d9713829ff247cdb302d/ports/ffmpeg/encode/codec.vive#L370-L398) · [Native write](https://github.com/vive-code-lang/vive/blob/b9d23b1eea1487a30895d9713829ff247cdb302d/ports/ffmpeg/encode/host.c#L398-L428) · [Pinned FFmpeg contract](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/avformat.h#L2592-L2604) |

The checked ticket first exists **after** the take. While the queue owns a packet, native code controls its tag, mutex, wakeup and disposal. Cancellation clears the tagged slot and unreferences its audio packet or video frame. The producer and consumer use the same packet data reference through the two FFmpeg moves. This establishes the source of the pre-mux data pointer. FFmpeg controls buffering and I/O after submission. [Native cancellation](https://github.com/vive-code-lang/vive/blob/b9d23b1eea1487a30895d9713829ff247cdb302d/ports/ffmpeg/recode/parallel.c#L341-L366) · [FFmpeg packet move](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/packet.c#L489-L493)

The selected profile maps video first. The first audio stream must be mono 48 kHz PCM S16LE, and its packets use the same encoder-thread muxer. Its CLI excludes finite video limits, `-an` and `-vf hflip` in this profile. The checked worker’s result counters still count video frames and encoded video packets. Copied PCM writes do not increment them. Native FFmpeg supplies stream selection, timestamp rescaling and mux ordering. [CLI admission](https://github.com/vive-code-lang/vive/blob/b9d23b1eea1487a30895d9713829ff247cdb302d/ports/ffmpeg/encode/command.c#L67-L112) · [Stream setup](https://github.com/vive-code-lang/vive/blob/b9d23b1eea1487a30895d9713829ff247cdb302d/ports/ffmpeg/recode/parallel.c#L175-L199)

This assessment is a source review. The implementation commit contains negative cases for a live replacement writer, a second write and unpacking the ticket outside its owner module. Its separate runtime checker follows PCM data pointers, stream clocks and cleanup on ordinary, canceled and refused runs. Execution receipts and media comparisons belong to those qualification runs. [Compile-time cases](https://github.com/vive-code-lang/vive/blob/b9d23b1eea1487a30895d9713829ff247cdb302d/ports/ffmpeg/recode/parallel_custody_check.py#L17-L32) · [Runtime checker](https://github.com/vive-code-lang/vive/blob/b9d23b1eea1487a30895d9713829ff247cdb302d/ports/ffmpeg/recode/av/custody.py)

## Reproduction

The script reads both trees with Git and loads the existing token, diff and procedure helpers from immutable `58450412c838a3e33d4b22b0227e13429923bbc1`. Run from the repository root with Python and tiktoken 0.13.0.

```sh
python3 ports/ffmpeg/results/recode/av/authoring/count.py \
  --out /tmp/vive-recode-av-source-cost.json
cmp /tmp/vive-recode-av-source-cost.json \
  ports/ffmpeg/results/recode/av/authoring/source-cost.json
```
