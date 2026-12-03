# Source cost of the buffered decoder-to-encoder pipeline

The production command added **3,792 `o200k_base` tokens and 3,787 `cl100k_base` tokens** of checked application source over `fc09155c15ee972453a04eae1f4735a66183d631`. The application revision was `a096baad8cf1b459545ac04a481d6772cadd0fe6`, compiled with `07ba3363cd5da14675a82a273c0977d19c17fa09`. The new driver and stage protocol account for 2,643/2,638 tokens. Extensions to existing decoder and encoder bindings account for the remaining 1,149/1,149. [Frozen source counts](production.json) · [Command](../../../recode/README.md)

| Checked source | UTF-8 bytes | `o200k_base` | `cl100k_base` |
|---|---:|---:|---:|
| New pipeline driver | 6,510 | 1,597 | 1,591 |
| New stage protocol | 4,154 | 1,046 | 1,047 |
| Change to `transcode/media.vive` | 2,535 | 629 | 629 |
| Change to `encode/codec.vive` | 2,052 | 520 | 520 |
| **Incremental checked source** | **15,251** | **3,792** | **3,787** |
| Pre-existing definitions in the two imported modules | 14,825 | 3,915 | 3,914 |
| **All four checked files, each counted once** | **30,076** | **7,707** | **7,701** |

The old binding files were byte-identical at the scratch base and at `fc09155`. All 45 previous procedure definitions remain verbatim in production. Twelve decoder and nineteen encoder routines lie on static call paths from `recode_mpeg4`. These counts describe the source that the entry can call. Actual calls depend on the input and on which operations succeed. [Driver](../../../recode/driver.vive) · [Stage protocol](../../../recode/stages.vive)

## Native bridge and compiler

Each cell below gives `o200k_base` followed by `cl100k_base`. Added and removed chunks count contiguous changed whole lines separately. Net is the difference between tokenizing the complete before and after files. BPE can merge tokens across a changed line boundary, so subtracting the first two columns can differ slightly from net. The two new binding fragments, for example, have standalone costs of 630/630 and 521/521 versus net increases of 629/629 and 520/520. All source rows include comments.

| Production scope | Added chunks | Removed chunks | Net |
|---|---:|---:|---:|
| C codec bridge and native headers, including diagnostic hooks | 2,593 / 2,571 | 301 / 300 | +2,291 / +2,270 |
| Shared C input registration and remux caller | 270 / 270 | 87 / 87 | +183 / +183 |
| C command parser | 294 / 290 | 33 / 33 | +261 / +257 |
| Python build wiring | 239 / 237 | 112 / 111 | +127 / +126 |
| Core resolver implementation over its pre-feature version | 870 / 855 | 285 / 283 | +584 / +572 |

The C rows compare the application with the acquired-input release `fc09155`. They include the native code that passes decoded frame storage to the encoder and the shared registration changes that prevent a second job input from replacing the first. Existing FFmpeg demux, compression and mux routines are outside the source delta. [Native frame bridge](../../../recode/host.c) · [Shared input handling](../../../media_io.c)

The first Core resolver, `fd81f5b02fef3a5db15748f1612365a416aa9b8a`, let independent modules declare private procedures with the same name. The indexed version at `07ba336` retained that behavior. Their implementation changed two Lean files. The first change added a net 425/427 tokens and the indexed follow-up added a net 159/145. The existing CLI already accepted separate trust grants for the two authority modules. The new private-name regression file uses 1,310/1,321 tokens, counted separately from the implementation. Application fixtures, benchmark harnesses and specification prose are outside these rows. [Name resolution](https://github.com/vive-code-lang/vive/blob/07ba3363cd5da14675a82a273c0977d19c17fa09/core/Vive/Values/Syntax.lean) · [Checked calls](https://github.com/vive-code-lang/vive/blob/07ba3363cd5da14675a82a273c0977d19c17fa09/core/Vive/Values/Check.lean) · [Resolver tests](../../../../../core/bench/foreign/private_names.py)

## Scratch implementation

The first scratch implementation used a single trusted module for the decoder and encoder bindings. Its three files totaled 7,322 `o200k_base` tokens and 7,316 `cl100k_base` tokens. The bridge, stage protocol and driver account for 3,325 and 3,320 of those tokens. [Scratch counts and procedure inventory](scratch.json)

| Scratch source | UTF-8 bytes | `o200k_base` | `cl100k_base` |
|---|---:|---:|---:|
| Existing bindings as assembled, including their shared import | 15,151 | 3,997 | 3,996 |
| New frame and handle bridge | 2,293 | 605 | 605 |
| New stage protocol | 4,092 | 1,029 | 1,030 |
| New pipeline driver | 6,820 | 1,691 | 1,685 |
| **Whole scratch program** | **28,356** | **7,322** | **7,316** |

The assembler reused `transcode/media.vive` and `encode/codec.vive` from `96ea31c750120416e6613cf03032dc5e7f2fca1e`. It emitted one storage import, then prefixed each module’s private `raw_*` names to avoid collisions. Of 45 pre-existing procedure definitions, `discard_packet` and `release_sent` matched verbatim. In the other 43, only the private names changed. All 20 resource declarations matched verbatim. All 39 foreign declarations received the mechanical prefix. The inventory checks whole procedure text, including its signature. The three newly written sections contain no whole procedure copied verbatim from the four previous binding and driver files.

The scratch snapshot is the measured version after development. The subsequent gated version came from the same workstream. Neither supplies an independent first-author trial. Counts include comments and whitespace. Generated C, binaries, prompts, interaction traces and billed model tokens are outside the source measure.

## First gate review

The next candidate imported the two authority modules directly. All 45 existing procedures survived verbatim, and 31 lay on source call paths from `recode_mpeg4`. The complete pre-existing binding files account for 3,915/3,914 tokens. Counting them once, the four-file program was 7,507/7,501 tokens. Its incremental checked source was 3,592/3,587. The driver contributed 1,693/1,687 and the stage protocol 1,046/1,047. The decoder binding grew by 333/333 and the encoder binding by 520/520. The first gate still exposed the recode input as the ordinary decoder’s `Input`, so a caller could select the other command’s close operation. [First gate counts](gate-review.json)

The shipping repair wraps the registered input in `RecodeInput` and moves stream selection and packet reads behind that type. A caller can no longer exchange it with an ordinary decoder input at close or encoder setup. The shared native input owner keeps its claim through close for the rest of the job. The repaired checked sources add 200 tokens under each tokenizer over the first gate and 467 over the original scratch additions. [Input and frame gates](../../../transcode/media.vive) · [Encoder picture transitions](../../../encode/codec.vive) · [Ownership rejection cases](../../../recode/custody_check.py)

## Reproduction

Run the counter from the repository root with Python and tiktoken. The production replay reads the selected files from Git. [Counter](count.py)

```sh
python3 ports/ffmpeg/results/recode/authoring/count.py \
    --app a096baad8cf1b459545ac04a481d6772cadd0fe6 \
    --base fc09155c15ee972453a04eae1f4735a66183d631 \
    --host-base fc09155c15ee972453a04eae1f4735a66183d631 \
    --compiler 07ba3363cd5da14675a82a273c0977d19c17fa09 \
    --resolver-change fd81f5b02fef3a5db15748f1612365a416aa9b8a \
    --resolver-change 07ba3363cd5da14675a82a273c0977d19c17fa09 \
    --out /tmp/recode-production-count.json
```

The [scratch sources](scratch-source.tar.gz) contain the assembler, bridge additions and three measured Vive files. The counter reconstructs the inherited source from Git and verifies that it reproduces the measured bindings.

```sh
python3 ports/ffmpeg/results/recode/authoring/count.py \
    --scratch ports/ffmpeg/results/recode/authoring/scratch-source.tar.gz \
    --out /tmp/recode-scratch-count.json
```

The [first gate sources](first-gate-source.tar.gz) contain the driver, stages and the patch to the original bindings. Replay that measurement from the repository root.

```sh
GATE=$(mktemp -d)
git archive 96ea31c750120416e6613cf03032dc5e7f2fca1e \
  ports/ffmpeg/transcode/media.vive ports/ffmpeg/encode/codec.vive | tar -x -C "$GATE"
tar -xzf ports/ffmpeg/results/recode/authoring/first-gate-source.tar.gz -C "$GATE"
patch -d "$GATE" -p1 < "$GATE/bridge-modules.patch"
mkdir -p "$GATE/ports/ffmpeg/recode"
cp "$GATE/driver.vive" "$GATE/stages.vive" "$GATE/ports/ffmpeg/recode/"
python3 ports/ffmpeg/results/recode/authoring/count.py --gate "$GATE" --out /tmp/recode-gate-count.json
```
