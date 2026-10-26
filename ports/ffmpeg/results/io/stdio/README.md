# Standalone output-file identity

The PCM, image and Y4M writers share `open_output`. On macOS, the old command at `0b7c70311617878a987bd61dd192677b0ff06bc1` accepted an output symlink that moved onto its input at the writable open. The command at `c02d7f367da45aaef6c86fc96eba442518bbf5eb` refused all three and preserved both the input and the neighboring file. [Historical observations](macos-baseline.json) · [Ordinary observations](macos.json) · [ASan/UBSan observations](macos-sanitized.json)

| Input | Original bytes | Bytes remaining with the old opener | Bytes remaining after repair |
| --- | ---: | ---: | ---: |
| PCM16 | 128 | 0 | 128 |
| RGBA → QOI | 16 | 42 | 16 |
| Planar YUV420P → Y4M | 6 | 54 | 6 |

The test moves an output symlink atomically from a distinct neighbor onto the live input immediately before the program’s actual `open` or `fopen`. The interposer checks the device and inode on both sides of the rename. Each profile also runs with a stable input alias and with a distinct target. For the latter, the checker verifies the written PCM bytes, QOI pixels or Y4M frame. Nine PCM controls cover exclusive create, refusal of an existing file without overwrite, shortening a longer regular file, hard links, the same path, aliased stdout, append-mode stdout, actual stdin/stdout pipes and a flushed write error. The inherited stdout-alias fixture opens its descriptor without truncating the input first. [Portable checker](../../../stdio_check.py)

The new opener obtains the input identity from its live descriptor. It opens a named output without `O_TRUNC`, checks the acquired descriptor, then truncates an admitted regular overwrite and passes that same descriptor to `fdopen`. An ordinary stdout descriptor keeps its current offset and mode. A failed comparison returns before truncation. A later error opening the stdio stream can still follow truncation of an admitted distinct output. The witness covers this acquisition race and the listed compatibility cases. [Runtime source](../../../main.c)

## Builds and reproduction

The macOS cases ran on Darwin 25.6.0 arm64 with Apple Clang 21.0.0. The original and repaired standalone executables used their respective Git-archived media and runtime sources and the same `nativeC` built from `427195f274dcc7b2f121a2bc3d3dd77001e2cf7d`. The standalone builds omitted the optional FFmpeg library link. The ordinary repaired command was 155,864 bytes. The 402,488-byte instrumented command imported nine ASan access reporters and five UBSan handlers. Halt-on-error sanitizer logs remained empty. Both repaired result files compare byte-for-byte. The Darwin flush-error control uses a zero file-size limit with the signal ignored so the command must report the write failure.

Set `source` to a checkout of the runtime revision, `compiler` to the pinned `nativeC` executable, and `work` to a scratch directory. The current checker needs a C compiler to build its test interposer. On Darwin it uses dyld interposition and on Linux it uses libc symbol interposition.

```sh
python3 "$source/ports/ffmpeg/build.py" --native-c "$compiler" --out "$work/ordinary"
python3 ports/ffmpeg/stdio_check.py --app "$work/ordinary/vive-ffmpeg" --report ordinary.json
python3 "$source/ports/ffmpeg/build.py" --native-c "$compiler" --sanitize --out "$work/sanitized"
python3 ports/ffmpeg/stdio_check.py --app "$work/sanitized/vive-ffmpeg" --report sanitized.json
```

The `--baseline` switch requires the historical binary to accept each retarget and change its disposable input. Omit it when grading the repair.

## Earlier Linux evidence

A previous Linux run used media sources at `427195f274dcc7b2f121a2bc3d3dd77001e2cf7d`, `nativeC` from `4f0088599786dac617866c53603416c915ac46da`, Clang 18 and the pinned stock FFmpeg libraries. It exercised the three standalone dispatch paths in both the original and patched binaries. Applying its retained one-file patch to that source reproduces the exact `main.c` at `c02d7f3`. All nine fixed writable-open cases and all nine PCM controls per binary passed, including an actual `/dev/full` flush error. The three historical retargets changed their inputs in precisely the same way seen on macOS.

The Linux JSON projects the original four owner-run reports. It retains statuses, byte lengths, preservation flags and whether the recorded inode identity changed, and omits temporary paths and absolute inode numbers. Its PCM rows record exit codes; the retained original script checked the actual bytes. [Earlier Linux observations](linux-reported.json)

The consolidated checker was subsequently run unchanged on Linux x86-64 against both earlier binaries and a fresh build from the published `c02d7f3` media source. That build used its `0316e1041591dc4266f245edd2f4c2fdbb62d839` Core/stdlib sources, compiler `400976bea5bd0b35a9ce53f661dd409472e7f077`, Clang 18 and the repaired FFmpeg libraries. All 18 cases passed on each binary in its designated mode. The complete published-source result equals the patched binary’s raw result byte-for-byte. All nine writable-open rows also match the corresponding macOS rows, and all nine PCM exit statuses agree. The Linux write fault used `/dev/full`. [Raw published-source Linux replay](linux-published.json)
