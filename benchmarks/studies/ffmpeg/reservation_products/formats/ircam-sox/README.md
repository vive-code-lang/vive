# IRCAM and SoX audio headers and commands

R58 integrated the SoX source at `7b3b36409868c18915b1a92b901792adaf286e82` and IRCAM at `b76e59531b6f89aa6f30fe06f236a5b84febb960` into `7e9b631f5de8a6921c47605b684d561674f9f115`. The public preparation restores the original private R53 compiler, `29176212`, and all three providers for IRCAM, SoX and PCM. Twenty-one emitted C/header files matched the original provider files byte for byte.

`ffmpeg-port-ircam` and `ffmpeg-port-sox` each have two measured operations.

- The original C receiver allocates a fresh AVFormatContext and a 256-byte custom AVIO, calls the installed demuxer's read_header function and frees both. The stored per-origin repeat counts are the ones calibrated for the original study. The qualification records public codec, rate, layout, bit depth, block alignment, AVIO position and SoX metadata. Allocator call counts have separate original conformance records.
- Each complete FFmpeg command opens the source from a file or true stdin and decodes the full stream to signed 32-bit PCM with the null muxer. The timer includes process startup. Qualification renders and compares every PCM byte.

Both official and Git FFmpeg 8.1.1 sources use the original narrow configuration and independent pristine, corrected C and installed checked arms. The inputs are the two canonical one-second `fate-lavf` files, a short big-endian SoX comment, a long little-endian three-channel SoX file, a short big-endian IRCAM float stream and a long little-endian IRCAM stereo stream. The four authored files matched their original bytes and both `fate-lavf` files matched the upstream reference checksums in both SDKs.

## Why the SDK configuration matters

On Xeon Platinum 8573C, six paired rotations for each of 12 header jobs put the checked/corrected-C median between 0.855× and 0.913× in the rebuilt original configuration. A broader FFmpeg SDK gave 1.12× to 1.16× on the same inputs. A separate 12-rotation control on the same CPU relinked the historical narrow SDK archives to the C receivers and rotated them with the broader SDK. The original-library ratios were 0.855× to 0.894×, and the broader library ratios were 1.124× to 1.152×. The changed ratio follows the linked SDK. The experiment changes several configure options together, so the individual flag or host routine is unresolved. The original R58 run on its source machine reported 0.997× to 1.011×.

`sox-xeon.json.gz` and `ircam-xeon.json.gz` contain the narrow public-source results. The two `*-broad-sdk-xeon.json.gz` receipts and `header-sdk-comparison.json.gz` retain the separate SDK controls. To replay the wider configuration, prepare `vp9-reorder-parser` to build the shared format SDK, then pass its `official-stock` and `git-stock` build directories to a fresh `ircam-sox` cache. The default Linux build needs NASM for the historical x86 assembly configuration. [Build and run](../README.md)
