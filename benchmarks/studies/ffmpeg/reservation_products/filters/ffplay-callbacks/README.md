# Registered FFplay callbacks

`./benchmarks/bench study ffmpeg-port-ffplay-callbacks` runs the color-selection callback on the Git-source FFplay player. The runner exposes 43 jobs for each of the Git and official FFmpeg 8.1.1 releases. Each job compares the named native and checked players, verifies its complete native output and counts instructions in the original callback or actor. [Job names, arms and source revisions](study.json) · [Original reservation counters](fixtures/historical-counters.json)

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py stage ffplay-callbacks --sources /tmp/ffplay-sources
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build ffplay-callbacks --sources /tmp/ffplay-sources --cache /tmp/ffplay-products
./benchmarks/bench study ffmpeg-port-ffplay-callbacks -- --cache /tmp/ffplay-products --job git-visual-clock-compact
```

Linux needs SDL2 development headers, Clang and Valgrind. The preparer reuses configured release SDKs and builds the registered FFplay translation unit, the selected provider and its observer. The first native witness and each Valgrind child have separate process CPU and wall observations. `guest_instructions` covers the named region. The reconstructed products isolate the selected FFplay feature on each release SDK. The historical reservation also retained cumulative players with earlier codec, format and FFplay providers enabled.

| Original stage | Registered work and output witness |
| --- | --- |
| S24 color selection | 32,768 mode selections and resets. Cached display runs for 32 or 2,048 frames, and fresh display runs for 16 or 256. The native, exported and local selector forms retain the SDL output. |
| S25–S27 presentation | Open the window 32 times or present 128 empty, video or waveform screens. Exercise all three 128-presentation background modes and 64 clean or dirty bitmap stages. The actors check the observed rectangles, screen pixels, texture and reset state. |
| S28–S30 options and lists | Run 256 input-format, decoder, sync or show-mode callbacks per selected spelling, including accepted and refused long options. Append 256 filters and release 257 list states. The independent native witness checks return values, option custody and list contents. |
| S31 filter pump | Count the real FFplay audio and video workers separately on the same 39 timestamped compressed packets. Native output includes 185,344 active PCM bytes or 196,608 canonical rendered bytes. The reconstructed Matroska container can carry different writer metadata. |
| S32 picture front | Count registered refresh on the 300-state queue, clock and release history. Check all 278,528 rendered bytes and the complete ordered state trace. The original ordinary and Valgrind traces each have their own reference. |
| S33 SDL audio callback | Execute 448 real callback entries. Check the complete SDL state transcript and 17,904 PCM bytes. The original ordinary and guest executions have separate PCM and trace references. |
| S34 spectrum column | Execute 48 native AVTX transforms and write 24 locked columns of 64 pixels. The actor supplies the retained native bin tape after each transform and checks 24,960 bin bytes and 6,144 ARGB bytes. `spectrum-column-scalar` also issues the later `701019b1` row and compares it with the earlier checked row and stock. |
| S36 visual clock | Count the actual refresh decision on 24 exact clock inputs. The display observer records whether the player presented and the previous clock value at that point. A separate 186-state job preserves the rounding modes and its role-specific guest results. Both the `8759ebc0` source and the `1f6cc142` compact source use the independently source-built `f820b986` compiler. |
| S38 subtitle retirement | Play 84 generated video frames and three PGS packets, then count the first physical retirement of two uploaded rectangles. The native witness reads every cleared BGRA byte, checks both 7,680-byte texture pitches and verifies that FFmpeg released the subtitle. The measured build uses the original two-lock, two-clear and two-unlock observer. |

The media builder recreates the S24 bars and stereo WAV, the S31 packet stream, and the S38 movie. The S38 raw ramp reproduces all 1,814,400 visible video bytes. Its sample aspect ratio is 16∶15. Repeating the original first PGS composition at 125, 1,000 and 1,875 ms reproduces the three 26,127-byte subtitle packets. All 87 compressed packets, timestamps and keyframe flags were compared with the original movie. The offline `subtitle-retirement` job encodes two independently drawn rectangles and checks all 85,201 decoded palette indices. `subtitle-retirement-original` uses the original six FATE segments. `--input fate=/path/to/fate-suite` reads them from an existing `sub/pgs_sub.sup`. [Fixture notice](fixtures/NOTICE.md) · [FFmpeg FATE subtitle corpus](https://fate-suite.ffmpeg.org/sub/) · [Fixture construction](media.py)

On the held FFmpeg SDKs, issuing, compiling and linking the three default color roles took 21.66 seconds for the Git source and 20.96 seconds for the official source in empty actor directories. Repeating the same public build took 14.51 and 21.71 seconds, respectively. The role receipts preserve the CPU and wall clocks separately. [Linux qualification](qualification-linux.json)

The earlier R33 player observation counted 3,360 H.264 predictor and 3,360 writer calls in an unstripped twin. It records decoder dispatch. The S35 AVTX lifecycle and S37 early-drop histories supplied qualification evidence. The marked clock, worker, spectrum and retirement rows above preserve their own original measurements. [Linux qualification](qualification-linux.json) · [Measured costs and controls](diagnostics.md)
