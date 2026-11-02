# Registered 4X Movie decoder

The default job decodes the complete version-1 FATE film with FFmpeg's public 4XM decoder. The original R41 receiver loads its video packets before timing, then measures thread CPU and monotonic wall time around each `avcodec_send_packet` / `avcodec_receive_frame` pair. It compares all active rows after each call and reads its first and last AVFrames after decoder teardown. [Original receiver](resident.c) · [Registered job](driver.py)

| Retained input | Video packets | Output pictures | Active pixel bytes | Required refusals |
| --- | ---: | ---: | ---: | ---: |
| Version 1 | 27 | 15 | 9,216,000 | 0 |
| Version 2 | 174 | 174 | 9,354,240 | 0 |
| Dracula | 50 | 26 | 15,974,400 | 1, packet 49 |
| Five independent version-2 IFR2 packets | 5 | 5 | 268,800 | 0 |

The stock FFmpeg command produces the complete film reference. The independent IFR2 oracle reconstructs each 16×16 tile from two packed colors and sixteen selector fields. All four source references matched the original Git-checkout and official-tarball SDK evidence. The complete original file and stdin commands, the marked resident calls and the current four-frame file/stdin commands have distinct timer boundaries. [IFR2 oracle](oracle.py) · [80 restored and 100 rebuilt observations](../results/fourxm-qualification.json.gz)

The four original timed arms were stock, checked prediction at `119a5f92`, checked packet/output guards at `6867577a` and checked intra decoding at `28dec4c2`. The latter source and its `3ad66493` qualification revision have identical complete build inputs. The source replay adds fixed-width copy at `a0b38e05`, the five-root P-stream provider at `34a10b97`, the classic RGB and row providers at `92798613` and `410f708a`, and the two-pass IDCT provider at `a2eade61` under each frozen compiler. The original R41 program and rebuilt consumers call external Vive exports. The generated local-header experiment retained the same thirteen external references and is excluded from the ten-arm comparisons. [Frozen source roles and shared inputs](study.json)

The original fixed R41 clock is `work/2026-10-28/bmp-codec-f89-ffmpeg-bmp-codec-f89/payloads/fourxm-8afd292d-fixed-clock`, with actors in `fourxm-8afd292d-original-clock-participants`. It recorded 80 admitted groups, 20 excluded groups and 1,044 child processes across two SDK origins. The four independent SDK recovery is in `r41-fourxm-four-recovered-sdks`. Its conformance observations are separate from those clock groups.

The pinned version-1 public mirror matched the 430,000-byte original media byte-for-byte. FFmpeg's FATE source names the version-1 and version-2 fixtures. Supply the original named films with `--input` when using a local media cache. This qualification used the restored version-2 and Dracula films. [Version-1 mirror](https://github.com/luke-cha/fate-suite/blob/2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/video/4xm/version1.mp4) · [FFmpeg FATE targets](https://github.com/FFmpeg/FFmpeg/blob/n8.1.1/tests/fate/video.mak)

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py stage fourxm --cache "$CACHE"
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build fourxm --cache "$CACHE" --archive "$FFMPEG_ARCHIVE" --cc clang-18 --tool before-core="$BEFORE_CORE" --tool after-core="$AFTER_CORE"
./benchmarks/bench study ffmpeg-port-fourxm --cache "$CACHE" --job registered-version1 --rounds 2
./benchmarks/bench study ffmpeg-port-fourxm --cache "$CACHE" --all-jobs --input version1="$V1" --input version2="$V2" --input dracula="$DRACULA"
```

The full-film clocks, original marked picture profiles and paired native picture clocks are in the [registered measurement report](MEASUREMENTS.md).
