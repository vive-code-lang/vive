# Checked media playback with SDL2

For the full upstream FFplay executable and its Surface workers, see [the upstream player](upstream/README.md).

The audio codec profiles are documented under [WAVE](../wave/README.md) and [FLAC decode](../flac_decode.md); video input uses [YUV4MPEG2](../upstream/y4m.md). Playback qualification covers the selected SDL backend, not physical devices.

`vive-ffplay` plays integer PCM WAVE and native FLAC on an SDL2 audio device. On Apple arm64 and Linux x86-64, it presents progressive eight-bit YUV4MPEG2 frames using the checked planar converter. It reads regular files or standard input and produces no encoded output. Use `-autoexit` to return after playback. Without it the event loop waits at EOF until quit.

```sh
W=.research-cache/ffmpeg/ffplay-workload
python3 ports/ffmpeg/play/reference.py --out "$W"
python3 ports/ffmpeg/play/build.py --native-c core/.lake/build/bin/nativeC \
  --sdl-prefix "$W/sdl" --out "$W/player"
"$W/player/vive-ffplay" -nodisp -autoexit -ss 250ms -t 1 -f wav music.wav
"$W/player/vive-ffplay" -autoexit -an -f yuv4mpegpipe pictures.y4m
cat music.flac | "$W/player/vive-ffplay" -nodisp -autoexit -f flac -
```

The first command builds unmodified FFplay 8.1.1 from the existing pinned FFmpeg archive and SDL 2.32.10 in the ignored directory. Supply `--sdl-prefix` to reuse an exact installation or `--sdl-tar` for an existing release archive. `build.py` also accepts ordinary SDL2 through `pkg-config`. On Apple arm64 and Linux x86-64 the default video build uses the checked Surface color procedure and links only SDL2 and system libraries. `--audio-only` omits video. On other hosts, `--reference-dir "$W"` enables video using libswscale from the matched stock build. The portable scalar implementation has separate qualification from architecture-specific SIMD rounding. `SDL_AUDIODRIVER=dummy SDL_VIDEODRIVER=dummy SDL_RENDER_DRIVER=software` selects the two real headless backends used in the tests. Normal invocation asks SDL for the platform's default devices. [FFmpeg source pin](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1), [SDL source pin](https://github.com/libsdl-org/SDL/tree/5d249570393f7a37e037abf22cd6012a4cc56a71).

## Supported controls

- Input accepts a path, `-i PATH`, `-`, or `pipe:0`. Files recognize WAVE, FLAC and, in the video build, Y4M. On stdin specify `-f flac` or `-f yuv4mpegpipe` for those formats. The default stdin decoder is WAVE.
- `-ss` and `-t` accept nonnegative seconds, `s`, `ms`, `us`, `MM:SS` or `HH:MM:SS`, with at most six significant fractional digits. `-t` tests the starting timestamp of the whole packet. At exactly 10 fps, stock admits picture 1 at `-t 0.1` and excludes picture 3 at `-t 0.3` on this host. Surface compares the exact rational timestamp. At equality its binary64 expression permits the native compiler to contract the multiply and subtract just as in FFplay.
- `-volume N` clamps an integer to 0–100. `-stats` prints the checked audio or video clock on stderr. `-nostats`, `-nodisp`, `-vn`, `-an`, `-sn`, `-hide_banner`, `-v error`, `-loglevel error`, `-h` and `-version` are available. Unknown options refuse. The source or device failure exits nonzero. A malformed option returns 2. Previously played packets remain visible or audible when a later packet fails.
- Space or `p` pauses/resumes, `q`, Escape, a window quit event, SIGINT or SIGTERM exits. Left/right move ten seconds on seekable PCM WAVE and Y4M. Startup WAVE seek rounds to sample frames. A seek exactly at EOF selects zero samples. A seek beyond a finite WAVE selects the last indexed packet, as observed with stock. Raw Y4M selects the preceding packet at a backward startup seek.
- FLAC also permits a forward startup seek on files and pipes. Vive discards decoded samples through the requested frame. Stock's native demux index can start an earlier encoded block and can choose a different block on a pipe. The receipt records both actual sample origins. Interactive FLAC seek and multiplexed A/V playback are outside this player.

## Data and clock boundaries

The WAVE path calls the existing checked RIFF/RF64/BW64/RIFX chunk and sample converters. The SDL format is interleaved signed 16-bit native-endian, with integer U8/S16/S24/S32 inputs and 1–8 channels accepted when SDL can open that exact device format and rate. The compatibility WAVE demuxer interprets classic RIFX PCM sample payload as little-endian even though its chunk header is big-endian, matching this FFmpeg pin. FLAC uses the shared checked frame parser, CRC path and stream reader. The SDL device must accept the requested channels/rate without resampling. The program keeps eight audio periods in a ring and holds at most one additional decoded packet for an input pipe. SDL keeps serving callbacks while that input stalls.

The [CLI](options.vive) parses options and the [audio source](source.vive) identifies the format, walks WAVE chunks and applies seeks. Signed 16-bit PCM stays in the input buffer until the next pull. Other widths use a reusable conversion buffer. The [audio controller](audio_loop.vive) feeds whole frames into the [ring](audio_device.vive), and the [timing procedures](timing.vive) compute sample-clock rescaling, latency and drain state. Each SDL callback copies only whole available frames. The reported clock subtracts two device periods and can be negative at startup. `-autoexit` waits two empty callbacks after the last submitted sample in this player. Stock's command can exit before all decoded tail samples reach its device. The receipt compares both the stock decoder's packet checksums and the actual backend samples. [FFplay's audio queue and clock](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/fftools/ffplay.c), [PCM packet sizing and seek](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/pcm.c).

The [video input](video_input.vive) reads Y4M metadata, computes seek offsets and obtains each packet timestamp. The [video controller](video_loop.vive) anchors the first timestamp, excludes paused time and presents each picture when it is due. Both controllers use the same [event, range and seek rules](transport.vive). C owns the FILE handles, asynchronous pipe reader, SDL devices and buffer lifetimes. The existing Y4M library recognizes progressive `C420`, `C420jpeg` and `C420mpeg2`, frame markers with optional tags, source aspect ratio and full/limited range. The [checked display path](pixels.vive) takes three YUV420P views directly from the packet and writes `sws_planar_rgb` output into a locked BGR888 SDL texture. The player releases the lock before presenting the picture and selects the integer rounding used by the stock CPU path. On x86 the player chooses SSSE3 or MMXEXT when it opens the output device. FFmpeg's auto-scale clears source chroma location at conversion even when the demuxer supplied a value. Its optimized converter can leave the last RGB column untouched at odd widths. The checked path initializes that border whenever SDL lends a texture and presents only after conversion succeeds. Both adapters use linear texture scaling to match the stock window. Other build targets can use the native libswscale fallback. The retained RGBA comparison reads the real SDL renderer just before presentation. [Y4M demuxer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/yuv4mpegdec.c), [FFmpeg scale filter](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavfilter/vf_scale.c).

## Reproduce the comparisons

```sh
python3 ports/ffmpeg/play/check.py --stock "$W/stock/ffplay" --vive "$W/player/vive-ffplay" \
  --encoder /path/to/pinned/n8.1.1/ffmpeg --sdl-prefix "$W/sdl" --video \
  --out "$W/test" --report "$W/qualification.json"
python3 ports/ffmpeg/play/build.py --native-c core/.lake/build/bin/nativeC --sanitize \
  --sdl-prefix "$W/sdl" --reference-dir "$W" --out "$W/player-san"
python3 ports/ffmpeg/play/check.py --stock "$W/stock/ffplay" --vive "$W/player-san/vive-ffplay" \
  --encoder /path/to/pinned/n8.1.1/ffmpeg --sdl-prefix "$W/sdl" --video --sanitize \
  --out "$W/test-san" --report "$W/sanitize.json"
python3 ports/ffmpeg/play/measure.py --stock "$W/stock/ffplay" --vive "$W/player/vive-ffplay" \
  --sdl-prefix "$W/sdl" --fixtures "$W/test" --qualification "$W/qualification.json" \
  --report "$W/timing.json"
```

The independent encoder is used only to create genuine FLAC input from the authored integer PCM. `capture.c` is a test-only interposer. It observes the real SDL device callback, texture update and renderer readback while preserving the backend and callback. The measured binaries run without the interposer. The sanitizer covers emitted checked procedures and the player/reader glue. The separately built SDL and pinned FFmpeg libraries use their release configurations. Physical sound hardware and a physical display were not exercised.

## Native-scaler control on Apple M5 Max

The initial standalone player at `98c67b2bb7eb7a26081eff903b7026dba3b3d614` used the pinned native libswscale for RGB conversion. The following receipts belong to that revision.

In that control, release and ASan/UBSan each passed 34 audio comparisons, 20 Y4M comparisons, 11 refusal/unsupported cases, four separate compressed-input seek comparisons and 62 direct checked ABI cases on macOS 26.7.1. Source samples, packet boundaries and actual dummy callbacks agreed across the audio matrix. Vive delivered all 136,331 selected sample frames. The stock decoder produced all 136,331, but stock closed its device before the final 8,333 sample frames across five invocations. The retained source contains unsigned 8-bit, signed 16/24/32-bit, stereo and three-channel PCM, odd padded metadata, RF64, BW64, RIFX and real FFmpeg-compressed FLAC.

The 20 Y4M comparisons covered 88 presented pictures and matched 67,314 active RGB texture bytes and 96,992 presented RGBA bytes, including odd sizes, non-square pixels, full range, optional frame tags, file/pipe seek, durations and rational frame rates. At width 31 the pinned scaler leaves its final RGB column unwritten in one conversion path. Initializing the destination black made that column deterministic in the sanitized and release results. Both players accepted SDL pause, resume, quit and a ten-second relative seek. The checked player also quit while a pipe writer remained open after supplying only part of its declared PCM or Y4M input. With a half-delivered one-second WAVE, 2,048 SDL audio frames were already observable in the checked release during the two-second open-writer observation. Stock submitted zero during that window, then delivered 47,104 of 48,000 frames after EOF.

The checked code was generated with nativeC `fc5d5d5307b5efda65744ae73528238c06740a34` and compiled with Apple Clang 21.0.0. Each receipt preserves individual packet and device outcomes, frame clocks, visible image sizes and the treatment of malformed input. [Release evidence](results/qualification.json), [sanitizer evidence](results/sanitize.json).

The timing run used four balanced pairs plus one warmup per arm for each of three qualified inputs. All 24 timed commands and all six warmups exited 0. Wall time includes process launch, device/window setup, real-time playback, EOF handling and teardown. Each WAVE uses a 512-frame period at 8 kHz. The two-period checked drain adds about 128 ms, consistent with the observed audio differences. The Y4M cohort schedules frames at 30000/1001 fps. These numbers measure the commands' elapsed playback time on dummy backends. [All commands, raw observations and child CPU time](results/timing.json).

| Selected input | Stock median wall | Vive median wall |
|---|---:|---:|
| 128 ms WAVE | 341.555 ms | 467.942 ms |
| 512 ms WAVE | 737.743 ms | 868.829 ms |
| Eight Y4M pictures | 280.151 ms | 255.673 ms |

## Checked-color player on Apple arm64

The checked default's normal and ASan/UBSan executables each matched stock on 30 file/pipe Y4M cases. Across 138 pictures, all 11,918,010 RGB bytes passed into the SDL texture and all 15,897,872 RGBA bytes read back before presentation matched. The corpus adds explicit limited range, 320×192 and 640×360 pictures, and 8,193×2 and 2×8,193 edge cases. The 34 audio cases, 62 clock/ABI checks, 11 media refusals, four distinct FLAC seeks, and both stalled-writer quit cases also passed in each build.

An instrumented link denied all ten allocations made inside the checked color procedure over two real 17×13 frames. Each denial returned nonzero, retained the already presented full-frame prefix and left zero tracked owners. The normal player exported `vive_sws_planar_rgb` and linked only SDL2 and libSystem. The native scaler control executable occupied 1,528,328 bytes and the checked executable occupied 108,472 bytes. These are the linked executables on Apple arm64; both use the same separately installed SDL2 shared library. The native fallback also matched five representative stock texture/readback cases when built on the M5.  [Release comparison and allocator denials](results/checked-color/qualification.json), [ASan/UBSan comparison](results/checked-color/sanitize.json), [native fallback comparison](results/checked-color/native-fallback.json).

## Linux x86-64 playback

The standalone player and stock FFplay 8.1.1 ran against the same SDL 2.32.10 dummy devices on Linux x86-64. Release and ASan/UBSan each passed 34 audio cases, 20 file/pipe video cases, 62 clock/ABI checks, 11 media refusals, four compressed seeks and the open-writer audio/video quit cases. At `-ss 0.2 -t 0.1`, both players presented PTS 1 and 2 on this Linux build. Both presented PTS 1, 2 and 3 on the earlier Apple run. The corpus compares the selected build's stock packet timestamps and pixels. The Linux runs matched 66,162 RGB texture bytes and 95,456 presented RGBA bytes across 86 pictures. This x86-64 player used the pinned native libswscale fallback for video color conversion. [Release](results/linux-x86_64/qualification.json) · [ASan/UBSan](results/linux-x86_64/sanitize.json)

Linux SDL initializes D-Bus while opening the player. A one-file audio run with LeakSanitizer identified 630 bytes of process-global D-Bus allocations after exit under SDL's default setting. The standalone player requests D-Bus shutdown on SDL quit, leaving the environment override available. The same file and the full sanitized suite then exited cleanly with leak checking enabled. Physical audio and display hardware were outside these runs.
