# Checked transcode interface A/B

[media-forwarding.patch](media-forwarding.patch) changes 11 direct error branches to the existing checked `?` operator and shortens three error contracts to `err = why`. Applying the patch to the published source changes only `ports/ffmpeg/transcode/media.vive`. The public resource types, native calling conventions, refusal states and checked loop stay the same.

| Source, comments included | Baseline o200k / cl100k | Selected o200k / cl100k | Savings |
| --- | ---: | ---: | ---: |
| Typed media interface | 1,699 / 1,695 | 1,619 / 1,615 | 80 / 80 |
| Checked decode loop | 1,234 / 1,231 | 1,234 / 1,231 | 0 / 0 |
| Interface and loop | 2,933 / 2,926 | 2,853 / 2,846 | 80 / 80 |

The selected interface is 6,189 bytes, down from 6,543. The matched C loop is 1,147 / 1,143 tokens. That C file uses the existing C host interface directly. [Joined measurements](summary.json)

## Native qualification

Core emitted the same 22,921 C bytes before and after the patch. The optimized objects were identical at 2,376 bytes. The common-path ASan/UBSan objects were also identical at 7,584 bytes. The entire ordinary public and diagnostic CLI binaries matched byte-for-byte in a clean two-tree replay. The fully linked sanitizer executables embed their different build paths and differ as files.

The pinned Core parser returned identical nominal resource layouts, public argument types/liveness, ordinary exits, and all 19 private foreign signatures. Native export without the module grant refused. The baseline and selected clients each passed the 15 successful schedules, 15 natural refusals and 21 injected refusal paths, in both regular and ASan/UBSan modes. The fixtures, packet/frame traces, outputs and refusal records match across both sources. One discharged source control passed and four misuse programs failed for the same typed causes. [Raw QA data](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/transcode/ergonomics/raw-qa.json)

## Research controls

| Media interface | o200k / cl100k | Native result |
| --- | ---: | --- |
| Four early handle restores | 1,599 / 1,595 | Same optimized object; generated C and instrumented object differ |
| All eight early restores | 1,614 / 1,610 | Same optimized object; generated C and instrumented object differ |
| Private copied-handle helpers | 1,647 / 1,643 | Same optimized object; generated C and instrumented object differ |
| Private read-only projection helpers | 1,694 / 1,690 | Same optimized object; generated C and instrumented object differ |
| Direct read-only reference projections | 1,778 / 1,774 | Same optimized object; generated C and instrumented object differ |

The four early restores copy a private handle word and repack the owner before calling a native leaf. They save 20 more tokens than the selected patch, introduce temporary storage in generated C, and change the instrumented instructions. Read-only references require typed temporaries and explicit loan discharge. None of these controls adds allocator imports.

A separate source-template sketch tested four single-word constructors and five consuming destructors. It measured 1,407 / 1,403 interface tokens. A private word-field projection abbreviation alone measured 1,523 / 1,519. Together the sketches measured 1,311 / 1,307. These counts include the application declarations and exclude the unimplemented frontend mechanism. The scratch expander produces ordinary Core operations, checks the raw leaf's vacancy and exit shape, and leaves module privacy to the ordinary checker. A consuming leaf supplied as a constructor was rejected. An external module attempting to read `Input.h` was rejected after expansion. This syntax is not part of Vive. [Research-only patches and expander](research/README.md)

## Replay

Use source `73f88470bd5d2c50b5ba9bceca22060922732b5d`, compiler `a1b0682235cc38ab818062cecc247e7ddc0b7e1c`, acceptance drivers `b8bb7a2b7137409ec3eb619f341c12693254105a`, and FFmpeg 8.1.1 `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The linked stock and 12-component hybrid builds use the same builtin profile. The shared hybrid libraries were built at `e0ef85cc40af98180965efd6a411c82dcdf320e7`. Counts use tiktoken 0.13.0.

Run [replay.py](replay.py) beside the patch, using a fresh output directory. The replay retrieves the original interface probe at `92adcb674` and both frozen source trees from Git, applies the patch only inside the candidate tree, builds the real commands, checks the typed refusals, and retains the full per-run reports.

```sh
python3 /path/to/publication/replay.py --repo "$PWD" --work /tmp/vive-media-forwarding-ab \
  --native-c .research-cache/ffmpeg/releases/a1b0682235cc38ab818062cecc247e7ddc0b7e1c/core/.lake/build/bin/nativeC \
  --hybrid-build .research-cache/ffmpeg/vive-media-twelve-builtin/vive \
  --stock-build .research-cache/ffmpeg/vive-media-twelve-builtin/stock \
  --lean /path/to/lean-4.19.0/bin/lean
```

The `--lean` argument adds parsed interface equality to the replay. The native exporter, custody checker, matched FFmpeg builds and both tokenizer vocabularies must be available locally. Select an optional research variant using `--control` with a name from [the control index](research/README.md), and use a separate work directory. The [completed adoption replay](replay-receipt.json) records the independent checkout result. The ordinary and sanitizer comparisons grade behavior and artifact equality; this experiment has no performance timing.
