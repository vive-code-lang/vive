# PCM authoring pilot

Implementation correction: historical `map` results here used a compiler-generated C loop that bypassed the checked map body. Core `fc13a806` removes that path and compiles the ordinary checked source. The recorded measurements and source-token counts retain their named revisions; they do not establish current-source performance or completion of the native-Vive migration. [Current native boundary](../../../core/runtime/README.md)

Two fresh agents receive the same two packet-conversion tasks, one in Core Values and one in C11. Each submits source once before seeing a compiler or a test result. A single integration runner then builds and grades both submissions, retaining that first source and recording any subsequent repair. Both use the same pinned FFmpeg oracle. This pilot measures source tokens and whether an initial implementation passes the held-out checks. One agent per language cannot establish a language-wide advantage. It does not measure complete model token consumption.

Implement two caller-buffer procedures. `decode_s24be` converts signed packed 24-bit big-endian PCM to FFmpeg's left-justified 32-bit signed little-endian PCM. `encode_s24be` reverses the transformation, dropping the low eight bits. Return the number of destination bytes written on success. Uneven inputs or short outputs must refuse before modifying the destination or the result word. The host supplies valid, nonoverlapping views, which may be unaligned or empty. The empty input succeeds with zero bytes. Rejected inputs and unchanged destination tails are checked independently of FFmpeg's recovery policy.

The scoring surface uses complete files including comments, measured with `o200k_base` and `cl100k_base`. Report build success, oracle agreement, admitted and rejected cases, and the number of repair submissions separately. Compare implementations at this packet boundary; FFmpeg still owns frame packetization, timestamps and the rest of the multimedia stack.

## Results

| Source | First build | Accepted | Short destination | Partial input | `o200k_base` | `cl100k_base` |
|---|---|---:|---:|---:|---:|---:|
| Independent C11 submission | Passed | 120 | 48 | 60 | 306 | 306 |
| Independent Core submission | Passed | 120 | 48 | 60 | 457 | 457 |
| Core after adding packed 24-bit layouts | Passed | 120 | 48 | 60 | 103 | 102 |

The two independent submissions needed zero repairs. The compiler used for them was freshly built from Git revision `a65bd5012ce64f9a95d4e6b28fc0cc4e143071fd`. Both authors received the shared task above, the required names and ABI, and the instruction to submit before building, running or viewing tests. The Core author could consult the public byte-view and map syntax references. Neither author saw the other submission or FFmpeg’s implementation. The after-change version was written by the integrating agent with the results available. Its source-count improvement measures the new representation; it is not a third blind trial.

The stock vectors cover mono and stereo from zero through 65,536 frames per channel, including signed extremes and low bits discarded by 24-bit encoding. The grader varies buffer alignment and guards unused bytes. [First Core and C results](first.json) · [First Core source](first.vive) · [First C source](first.c) · [Mapped codec](../pcm24.vive) · [After-change results](mapped.json)

```sh
python3 ports/ffmpeg/authoring/check.py --reference .research-cache/ffmpeg/build/ffmpeg \
  ports/ffmpeg/authoring/first.c ports/ffmpeg/authoring/first.vive ports/ffmpeg/pcm24.vive
```
