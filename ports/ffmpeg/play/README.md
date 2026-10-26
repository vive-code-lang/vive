# Checked media playback with SDL2

`vive-ffplay` plays integer PCM WAVE and native FLAC on an SDL2 audio device. The optional video build presents progressive eight-bit YUV4MPEG2 frames on an SDL window. It reads regular files or standard input and produces no encoded output. Use `-autoexit` to return after playback. Without it the event loop waits at EOF until quit.

```sh
W=.research-cache/ffmpeg/ffplay-workload
python3 ports/ffmpeg/play/reference.py --out "$W"
python3 ports/ffmpeg/play/build.py --native-c core/.lake/build/bin/nativeC \
  --sdl-prefix "$W/sdl" --reference-dir "$W" --out "$W/player"
"$W/player/vive-ffplay" -nodisp -autoexit -ss 250ms -t 1 -f wav music.wav
"$W/player/vive-ffplay" -autoexit -an -f yuv4mpegpipe pictures.y4m
cat music.flac | "$W/player/vive-ffplay" -nodisp -autoexit -f flac -
```

The first command builds unmodified FFplay 8.1.1 from the existing pinned FFmpeg archive and SDL 2.32.10 in the ignored directory. Supply `--sdl-prefix` to reuse an exact installation or `--sdl-tar` for an existing release archive. `build.py` also accepts ordinary SDL2 through `pkg-config`. Omit `--reference-dir` for audio alone. The video build links the matched `libswscale` and `libavutil` that the stock build already produced. `SDL_AUDIODRIVER=dummy SDL_VIDEODRIVER=dummy SDL_RENDER_DRIVER=software` selects the two real headless backends used in the tests. Normal invocation asks SDL for the platform's default devices. [FFmpeg source pin](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1), [SDL source pin](https://github.com/libsdl-org/SDL/tree/5d249570393f7a37e037abf22cd6012a4cc56a71).

## Supported controls

- Input accepts a path, `-i PATH`, `-`, or `pipe:0`. Files recognize WAVE, FLAC and, in the video build, Y4M. On stdin specify `-f flac` or `-f yuv4mpegpipe` for those formats. The default stdin decoder is WAVE.
- `-ss` and `-t` accept nonnegative seconds, `s`, `ms`, `us`, `MM:SS` or `HH:MM:SS`, with at most six significant fractional digits. `-t` tests the starting timestamp of the whole packet. At exactly 10 fps, stock admits picture 1 at `-t 0.1` and excludes picture 3 at `-t 0.3` on this host. Core compares the exact rational timestamp and consults the same native binary64 operation as ffplay at equality.
- `-volume N` clamps an integer to 0–100. `-stats` prints the checked audio or video clock on stderr. `-nostats`, `-nodisp`, `-vn`, `-an`, `-sn`, `-hide_banner`, `-v error`, `-loglevel error`, `-h` and `-version` are available. Unknown options refuse. The source or device failure exits nonzero. A malformed option returns 2. Previously played packets remain visible or audible when a later packet fails.
- Space or `p` pauses/resumes, `q`, Escape, a window quit event, SIGINT or SIGTERM exits. Left/right move ten seconds on seekable PCM WAVE and Y4M. Startup WAVE seek rounds to sample frames. A seek exactly at EOF selects zero samples. A seek beyond a finite WAVE selects the last indexed packet, as observed with stock. Raw Y4M selects the preceding packet at a backward startup seek.
- FLAC also permits a forward startup seek on files and pipes. Vive discards decoded samples through the requested frame. Stock's native demux index can start an earlier encoded block and can choose a different block on a pipe. The receipt records both actual sample origins. Interactive FLAC seek and multiplexed A/V playback are outside this player.

## Data and clock boundaries

The WAVE path calls the existing checked RIFF/RF64/BW64/RIFX chunk and sample converters. The SDL format is interleaved signed 16-bit native-endian, with integer U8/S16/S24/S32 inputs and 1–8 channels accepted when SDL can open that exact device format and rate. The compatibility WAVE demuxer interprets classic RIFX PCM sample payload as little-endian even though its chunk header is big-endian, matching this FFmpeg pin. FLAC uses the shared checked frame parser, CRC path and stream reader. The SDL device must accept the requested channels/rate without resampling. The program keeps eight audio periods in a ring and holds at most one additional decoded packet for an input pipe. SDL keeps serving callbacks while that input stalls.

`timing.vive` checks packet admission, sample-clock rescaling, latency and drain state. Each SDL callback copies only whole available frames. The reported clock subtracts two device periods and can be negative at startup. `-autoexit` waits two empty callbacks after the last submitted sample in this player. Stock's command can exit before all decoded tail samples reach its device. The receipt compares both the stock decoder's packet checksums and the actual backend samples. [FFplay's audio queue and clock](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/fftools/ffplay.c), [PCM packet sizing and seek](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/pcm.c).

`video.vive` checks each Y4M frame's rational PTS and the display width. The existing Y4M library recognizes progressive `C420`, `C420jpeg` and `C420mpeg2`, frame markers with optional tags, source aspect ratio and full/limited range. The SDL adapter uses the pinned native color conversion into `RGB0`, the same BGR888 texture format selected by stock's software renderer. FFmpeg's auto-scale clears source chroma location at conversion even when the demuxer supplied a value. Its optimized converter can leave the last RGB column untouched at odd widths. The adapter initializes the destination before conversion and sets linear texture scaling to match the stock window. Planar conversion itself remains in native libswscale in this build. The retained RGBA comparison reads the real SDL renderer just before presentation. [Y4M demuxer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/yuv4mpegdec.c), [FFmpeg scale filter](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavfilter/vf_scale.c).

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

## Observed on Apple M5 Max

Release and ASan/UBSan each passed 34 audio comparisons, 20 Y4M comparisons, 11 refusal/unsupported cases, four separate compressed-input seek comparisons and 62 direct checked ABI cases on macOS 26.7.1. Source samples, packet boundaries and actual dummy callbacks agreed across the audio matrix. Vive delivered all 136,331 selected sample frames. The stock decoder produced all 136,331, but stock closed its device before the final 8,333 sample frames across five invocations. The retained source contains unsigned 8-bit, signed 16/24/32-bit, stereo and three-channel PCM, odd padded metadata, RF64, BW64, RIFX and real FFmpeg-compressed FLAC.

The 20 Y4M comparisons covered 88 presented pictures and matched 67,314 active RGB texture bytes and 96,992 presented RGBA bytes, including odd sizes, non-square pixels, full range, optional frame tags, file/pipe seek, durations and rational frame rates. At width 31 the pinned scaler leaves its final RGB column unwritten in one conversion path. Initializing the destination black made that column deterministic in the sanitized and release results. Both players accepted SDL pause, resume, quit and a ten-second relative seek. The checked player also quit while a pipe writer remained open after supplying only part of its declared PCM or Y4M input. With a half-delivered one-second WAVE, 2,048 SDL audio frames were already observable in the checked release during the two-second open-writer observation. Stock submitted zero during that window, then delivered 47,104 of 48,000 frames after EOF.

The checked code was generated with nativeC `fc5d5d5307b5efda65744ae73528238c06740a34` and compiled with Apple Clang 21.0.0. Each receipt preserves individual packet and device outcomes, frame clocks, visible image sizes and the treatment of malformed input. [Release evidence](results/qualification.json), [sanitizer evidence](results/sanitize.json).

The timing run used four balanced pairs plus one warmup per arm for each of three qualified inputs. All 24 timed commands and all six warmups exited 0. Wall time includes process launch, device/window setup, real-time playback, EOF handling and teardown. Each WAVE uses a 512-frame period at 8 kHz. The two-period checked drain adds about 128 ms, consistent with the observed audio differences. The Y4M cohort schedules frames at 30000/1001 fps. These numbers measure the commands' elapsed playback time on dummy backends. [All commands, raw observations and child CPU time](results/timing.json).

| Selected input | Stock median wall | Vive median wall |
|---|---:|---:|
| 128 ms WAVE | 341.555 ms | 467.942 ms |
| 512 ms WAVE | 737.743 ms | 868.829 ms |
| Eight Y4M pictures | 280.151 ms | 255.673 ms |
