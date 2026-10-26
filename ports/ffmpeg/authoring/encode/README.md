# Buffered MPEG-4 scheduler control

The first C11 scheduler compiled and matched stock FFmpeg on all 14 admitted encodes. On a damaged Y4M input with `-xerror`, it accepted five frames but wrote only two packets. Stock reported an error and wrote all five. The original C returned on the hard read while three packets were still buffered. The first author submitted before seeing a compiler, host source or test fixture. The requirement to drain already accepted frames on a hard read was established by the stock comparison after that submission. [Original C](first.c) · [Author’s note](authors-note.txt)

The grader made one separately frozen repair. It remembers the input status, drains the encoder and then returns the original error. The repaired C and the checked Vive scheduler passed the same stock oracle on the libswscale host and both hosts with checked range maps. The selected release also protects numbered image inputs. Its complete normalized encoder reports agreed in ordinary and ASan/UBSan runs. [Repaired C](repaired.c) · [Independent oracle](../../encode/check.py) · [Selected results](selected.json) · [Selected raw reports](selected-evidence.tar.gz)

| Host and scheduler | Ordinary | ASan/UBSan |
|---|---|---|
| Original host, first C | First difference at `bad-marker-xerror` | Same first difference |
| Original host, repaired C and Vive | Both passed | Both passed |
| Checked range maps at `3a706b6`, repaired C and Vive | Both passed | Both passed |
| Numbered-image fix at `0b7c703`, repaired C and Vive | Both passed | Both passed |

Each passing run compared 392 encoded packets across 14 admitted cases, including two 129-frame B-picture runs, odd-sized 4:2:0, rational frame rates, pipes and full-range samples. The oracle checked packet payloads, encoder and mux clocks, decoded pictures, 20 input and limit cases, four corrupt-tail lookahead cases, four real I/O failures and 23 injected errors or retries. Client ASan/UBSan produced no findings. The original C runs stopped at the first assertion. The archives preserve the failed reports, the complete successful reports and per-packet timestamps. Repeated byte-identical reports share a single archive member. [Earlier results](results.json) · [Earlier raw reports](evidence.tar.gz)

All eight selected binaries passed 147 file and descriptor cases each. Every run accepted 39 outputs and refused 108 while preserving the complete input media. The suite covers 40 cases each for encoding, decoding and remuxing, plus 27 for numbered or literal PNG inputs. The latter include later members, holes, a dangling symlink to a hole and an output after the last member. Accepted QOI output matched stock byte for byte. All eight alias reports were byte-identical. [File-alias checker](../../io_alias_check.py) · [Selected results](selected.json)

On the 37-frame healthy clip each selected scheduler encountered 34 genuine send refusals, wrote 37 packets and wrote three after flush. A direct trace on `3a706b6` showed both implementations accepting and writing five frames on an injected sixth-read error, draining three and returning an error. Both released each of five resources once. Vive released encoder, frame, packet, output, input. C released packet, frame, output, encoder, input. The oracle checks physical ownership and packet contents. Its normalized report does not retain destructor order. [Supplemental observations](results.json)

## Source tokens

| Authored source | UTF-8 bytes | `o200k_base` | `cl100k_base` |
|---|---:|---:|---:|
| Original C, complete file | 3,757 | 1,003 | 1,003 |
| Repaired C, complete file | 3,772 | 1,010 | 1,010 |
| C leaf prototypes, already included above | 996 | 268 | 268 |
| Vive scheduler, `encode/driver.vive` | 4,661 | 1,124 | 1,126 |
| Vive resource types and native bindings, `encode/codec.vive` | 8,636 | 2,296 | 2,299 |
| Vive scheduler plus bindings | 13,297 | 3,420 | 3,425 |

Counts include comments and tokenize each whole file separately. The shared native leaf implementations and range maps are outside this scheduler comparison. The study records source size, one independent C submission and its grader-authored repair. Billed tokens and total authoring effort were unmeasured.

## Reproduction

The grading host was Darwin arm64 with Apple Clang 21.0.0. Stock FFmpeg 8.1.1 and the hybrid libraries came from the paired built-in build at `fc65c01c0218edebe81aa1181edcd720a85448f2`. Its FFmpeg revision was `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Set `NATIVE` to the `nativeC` executable built from `427195f274dcc7b2f121a2bc3d3dd77001e2cf7d`, `MEDIA` to the directory containing the paired `stock` and `vive` build directories, and `RECEIPT` to their `builtin-build.json`. That compiler and the selected application have the same complete Core Git tree. Run from the repository root with Python and tiktoken available. [Library build](../../upstream/media.md) · [Paired builder](build_control.py) · [Grader](grade.py)

```sh
set -e
APP=0b7c70311617878a987bd61dd192677b0ff06bc1
COMP=427195f274dcc7b2f121a2bc3d3dd77001e2cf7d
CAND=affb3ac5df12f142aa0d9e1bdb7d46fcb9be5699
CHECK=bf2113a06df163da4a2c9dc5204a48cc91888dea
GRADER=66a83e6e964e790a6a3a5b4ddc78929384b50a84
R=$(mktemp -d)
mkdir -p "$R/app" "$R/candidate" "$R/oracle" "$R/grader" "$R/pairs"
git archive "$APP" ports/ffmpeg core | tar -x -C "$R/app"
git archive "$CAND" ports/ffmpeg/authoring/encode/repaired.c | tar -x -C "$R/candidate"
git archive "$CHECK" ports/ffmpeg | tar -x -C "$R/oracle"
git archive "$GRADER" ports/ffmpeg | tar -x -C "$R/grader"
tools="$R/grader/ports/ffmpeg/authoring/encode"
for arm in public diagnostic public-sanitized diagnostic-sanitized; do
    set --
    case "$arm" in diagnostic*) set -- "$@" --diagnostic ;; esac
    case "$arm" in *sanitized) set -- "$@" --sanitize ;; esac
    python3 "$tools/build_control.py" --source-root "$R/app" --native-c "$NATIVE" \
        --ffmpeg-build "$MEDIA/vive" --work "$R/pairs/$arm" \
        --candidate "$R/candidate/ports/ffmpeg/authoring/encode/repaired.c" "$@"
done
python3 "$tools/grade.py" --source-revision "$APP" --compiler-revision "$COMP" \
    --checker-revision "$CHECK" --checker-root "$R/oracle" --candidate-revision "$CAND" \
    --candidate-name repaired.c --stock-build "$MEDIA/stock" --library-receipt "$RECEIPT" \
    --builds "$R/pairs" --out "$R/grade"
for arm in public diagnostic public-sanitized diagnostic-sanitized; do
    for scheduler in vive c; do
        base="$R/pairs/$arm/$scheduler"
        ASAN_OPTIONS="halt_on_error=1:log_path=$base/asan" \
        UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1:log_path=$base/ubsan" \
        python3 "$R/app/ports/ffmpeg/io_alias_check.py" --stock-build "$MEDIA/stock" \
            --app "$base/vive-ffmpeg" --report "$base/aliases.json"
        cmp "$R/pairs/public/vive/aliases.json" "$base/aliases.json"
        for log in "$base"/asan.* "$base"/ubsan.*; do test ! -f "$log"; done
    done
done
```

For the earlier comparison, use `APP=54d3812b765b03f4f54c2eaa7fcdb63dba4a4adf` for the libswscale host or `3a706b671ac88f1f662216808af63671bb4c86a1` for its checked range-map successor. Set `COMP` and `NATIVE` to the earlier compiler `4f0088599786dac617866c53603416c915ac46da` and run the encoder grader. To grade the first submission, set `CAND=a01d94d9d766c55cda64d548fb5f11acea07612d` and use `first.c` in place of `repaired.c`. Its grader exits with status 1 and retains the exact first mismatch and fixtures.

The paired builder runs the unmodified production builder twice at the same output path. It substitutes only the generated `encode_mpeg4.c`, compiles both schedulers with `-std=c11 -O3 -fPIC` and the same Core runtime include path, and records every compiler argument. The sanitizer arms add `-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer`. Diagnostic builds enable the encoder, remux and transcode hooks. All four selected pairs had 41 other emitted C sources, 41 other objects and one archive equal byte for byte. All 43 compiler argument lists matched. The baseline had 39 other sources, 39 other objects, one archive and 41 matching compiler calls.
