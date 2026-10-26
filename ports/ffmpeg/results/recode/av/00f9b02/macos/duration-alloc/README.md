# Matroska duration-copy refusal

The ordinary and ASan/UBSan diagnostic clients each refused all three simulated `av_dict_set` failures. At each call the shim returned `AVERROR(ENOMEM)`. Earlier copies had succeeded. Both workers then exited, the encoder joined the decoder, and every acquired native handle was released. No packet was submitted, no trailer ran, and the existing 24-byte destination was unchanged. Both controls reopened with four MPEG-4 video packets and five PCM audio packets. [Case results](result.json)

The replay uses the final compiler/link commands, generated objects and FFmpeg libraries from the archived `00f9b0215ad8bffc90def27bb54fe9c3012fb82f` builds. It renames `av_dict_set` only inside the archived `recode/parallel.c` translation unit. A separate shim forwards every call except the chosen new duration entry. This exercises the library error return without exhausting the allocator. The sanitized build instruments the client and generated code. Its prebuilt FFmpeg libraries retain their original compiler flags.

```sh
base=.research-cache/ffmpeg
probe=ports/ffmpeg/results/recode/av/00f9b02/macos/duration-alloc
python3 "$probe/probe.py" "$base/releases/00f9b0215ad8bffc90def27bb54fe9c3012fb82f" \
  "$base/m5-av-00f9b02/diagnostic/duration/global-input.mkv" \
  "$base/duration-alloc-00f9b02" --report "$base/duration-alloc-00f9b02/result.json"
```
