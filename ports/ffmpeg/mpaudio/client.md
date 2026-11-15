# Layer III presentation client

The raw PCM client opens `-f mp3` through pinned libavformat and passes its original packets and skip/discard metadata to the registered `mp3` fixed-point or `mp3float` decoder.

FFmpeg owns demuxing, packet timestamps, gapless presentation and the remaining decoder stages. Libswresample packs the decoder planes to interleaved little-endian S16 or F32 at the decoded rate and channel count. The default decoder in both tested builds is `mp3float`, including for S16 output. Explicit fixed-point decoding produces its own PCM. [Public API](client.h) · [Registered stages](registered.md)

`mpa_client_open` borrows a fresh `FILE *`. Seekable regular files expose their size. Standard input and other nonseekable descriptors remain streams. `mpa_client_next` returns one reference-counted PCM frame with its PTS, DTS, duration, rate and sample count. The caller releases each successful frame and may retain it past the next pull or client teardown. EOF and errors leave the destination frame untouched. `mpa_client_observe` exposes each incoming packet’s position, size, timestamps, duration and trim counts. `mpa_client_write` drains to an already-open stream and reports write failures. The calling command owns both files and its existing alias and overwrite policy. [Implementation](client.c)

The linked command selects an explicit `-f mp3` before `-i`. The fixed-only command takes precedence when the last input decoder option explicitly selects `mp3` and the raw output is `s16le`. Default and explicit `mp3float` requests, and fixed decoding to `f32le`, go to the linked decoder when enabled. The output accepts its matching `pcm_s16le` or `pcm_f32le` encoder name. Files, `file:` paths, `-`, `pipe:0` and `pipe:1` use the application’s existing output opener. The route label goes to stderr at info level. The command stops on the first bad packet and leaves previously presented PCM intact. [Command entry points](command.h) · [Standalone fixed command](fixed_command.md)

The client reports `registered-hybrid` for the pinned build configured with `--enable-libvive-mpaudio` and `stock-libavcodec` for the unmodified control. Both register the same decoder names. The receipt records the checked symbol imports from each decoder object. A forwarding build independently counted the checked header and side calls made after discovery. The stage-specific admission rules still apply within a registered stream. The presentation client follows FFmpeg’s own Xing/LAME and reservoir policies. [Per-input evidence and controls](results/client.json)

## Observed on macOS arm64

All 26 files matched stock for packet position, bytes, PTS, DTS, duration and skip/discard samples. Decoded frame PTS, DTS, duration, rate, channels and sample counts also matched, along with every PCM byte. Each file ran as both a seekable input and an actual OS pipe. Each transport exercised the default, fixed and float decoders with both raw formats, for 312 comparisons on each linked library. The corpus contains the eight official FATE streams and 18 deterministic LAME 3.100 encodes covering all nine standard sample rates in mono and stereo. The checked header and side functions each ran once per packet in the positive corpus.

| Transport | Packets | Presented frames | Samples per channel across inputs |
| --- | ---: | ---: | ---: |
| Seekable file | 2,106 | 2,094 | 2,193,303 |
| Nonseekable pipe | 2,106 | 2,095 | 2,199,967 |

Seventeen inputs have more presented samples on the pipe. For `mpeg1-joint-crc.mp3`, stock assigns 1,105 samples of leading skip to both transports and 658 samples of trailing discard only to the regular file. The first frame starts at PTS 353,600 and has 47 samples in both cases. The file presents 44,317 samples. The pipe presents 44,975. The packet clock is 1/14,112,000 seconds per tick.

A real protected stereo packet truncated to 37 bytes at EOF used the upstream padded-side path. The header call count was four and the side call count three. At 38 bytes both counts reached four. Both decoders reproduced stock’s bytes and frame timeline in each transport. A third packet with invalid `big_values` stopped decoding after the first two frames, preserving 4,796 bytes of S16 or 9,592 bytes of F32, exactly matching stock `ffmpeg -xerror`. Injected checked refusals on packets one and three exercised the same publication boundary. Invalid inputs produced no PCM. The retained first frame remained readable after client teardown. The client and the two forwarding exports ran under ASan/UBSan. The linked FFmpeg libraries used their release configuration.

The same 312 PCM comparisons ran through the MP3 command dispatcher linked with the application’s real `open_output`. The tests checked named output, standard output, `-y`, `-n`, same-path, hard-link, symlink and redirected-stdout aliases. Unsupported arguments and a refused input preserved an existing destination. A read-only output refused without changing its bytes. This harness isolates the MP3 dispatcher from other media commands. The measured inputs have a single sample rate and channel layout. No performance measurement was taken.

## Reproduce

Build pinned stock and registered FFmpeg executables, and generate the input corpus as described in [Registered MPEG Layer III decoding](registered.md). Supply the build pair’s directory, the original 15 samples and a LAME 3.100 shared library. The checker generates the other 11 channel/rate combinations into its own ignored work directory.

```sh
python3 ports/ffmpeg/mpaudio/client_check.py --sanitize \
  --registered .research-cache/ffmpeg/mpaudio-registered/layer3 \
  --samples .research-cache/ffmpeg/mpaudio-registered/samples \
  --lame /path/to/libmp3lame \
  --report ports/ffmpeg/mpaudio/results/client.json
```
