# Masked pixel rows in registered FFmpeg filters

Pre- and post-unification Core executed the same number of marked instructions on every two-input frame tested. Both emit scalar code for the explicit checked row. An earlier experimental compiler vectorized the bounded row and used 131,031 instructions for a 320 × 180 grayscale difference frame. The public checked loop used 902,151. The complete output planes matched the same C oracle. [Qualification data](qualification.json.gz) · [Reproduce the experiment](README.md)

## Where the instructions went

The table counts the actual FFmpeg `process_frame` on the Git distribution of FFmpeg 8.1.1, using an Intel Xeon Platinum 8573C and Clang 18. Each frozen count repeated in two blocks. The four programs share the same marked callback and input. [Marked client](source/threshold_cost.c) · [Frozen receiver](counts.py)

| Input | Mode | Repaired C | Historical saturated zip | Before unification | After unification |
| --- | --- | ---: | ---: | ---: | ---: |
| Gray8, 31 × 17 | Absolute | 14,267 | 14,096 | 23,029 | 23,029 |
| Gray8, 31 × 17 | Difference | 14,903 | 13,797 | 20,648 | 20,648 |
| Gray16LE, 31 × 17 | Absolute | 17,326 | 16,612 | 25,069 | 25,069 |
| Gray16LE, 31 × 17 | Difference | 16,650 | 16,275 | 22,803 | 22,803 |
| Gray8, 320 × 180 | Absolute | 187,554 | 159,850 | 1,161,190 | 1,161,190 |
| Gray8, 320 × 180 | Difference | 336,031 | 131,031 | 902,151 | 902,151 |
| Gray16LE, 320 × 180 | Absolute | 273,936 | 283,132 | 1,224,352 | 1,224,352 |
| Gray16LE, 320 × 180 | Difference | 407,237 | 239,677 | 965,257 | 965,257 |

Instruction attribution accounts for the entire difference on both large difference frames. On Gray8, `vive_threshold_row` used 820,440 instructions in each public build and 49,320 in the saturated zip. The other callback work used 81,711 in all three builds. On Gray16LE the row used 822,420 and 96,840, respectively, with 142,837 elsewhere. [Per-function counts](qualification.json.gz)

The public before and after row objects have identical 1,030-byte x86-64 text, with no vector-register operands. The historical selected object has 7,289 bytes of text, including packed unsigned byte and word subtraction and packed byte minimum instructions. Its compiler guarded the vector path with the element range of the captured cutoff. Applying that compiler to the earlier difference expression used 247,131 instructions on the large Gray8 frame. Changing the expression to explicit saturating subtraction followed by minimum reduced that to 131,031. The first checked and counted forms used 732,591 and 703,071. These are guest instructions in a marked callback. The separate native cases compare elapsed time against Clang C++ and Rust. [Original compiler and source roles](study.json) · [Two-input native cases](../../../../../cases/ports/ffmpeg/video/video_masked_threshold/case.toml) · [Three-input native cases](../../../../../cases/ports/ffmpeg/video/video_masked_clamp/case.toml)

## Original and rebuilt programs

The original **three-input clamp** registered 180 shapes for each origin, target and source form. Replaying the original ordinary, sanitizer and G4 guest programs gave 3,240 matching complete callback results. The separate width experiment matched 180 callbacks per build, changed six under its inverse, and checked 40 command outputs totaling 7,380,192 bytes for each of four build configurations. Its first film corpus contains 22 inputs. [Original three-input worker](source/clamp_row.vive) · [Original observations](history.json.gz)

The first **two-input threshold** replay matched 3,564 original callback results. Its later bounded-capture experiment reissued four checked exports byte for byte and reproduced all 1,584 registered results across the selected and inverse programs. The inverse changed 45 of 198 shapes in each distribution. File and stdin runs for all 29 films compared 44,273,460 complete output bytes per distribution. The eight native and AArch64 guard-page programs made 9,984 calls, including 7,176 refusals with the expected written prefix. All 16 original selected instruction counts repeated on the retained programs. [Original two-input worker](source/threshold_row.vive) · [Protected-page programs](source/captured.vive) · [Original product replay](qualification.json.gz)

The public build reconstructed 24 historical registrations across the Git and official FFmpeg distributions and linked eight further frozen registrations. The rebuilt historical programs matched 2,772 complete two-input callback wires, 1,080 initial clamp wires and 720 clamp width/inverse wires. They produced 116 complete two-input film outputs and 264 complete initial clamp outputs. The four rebuilt native guard-page programs passed 4,992 calls, including 3,588 refusals. The frozen before and after registrations matched 792 two-input and 720 three-input wires, plus 232 two-input and 176 three-input film outputs. [Registered callback oracle](source/frame-results.json.gz) · [Complete film cases](source/films.json) · [All fresh grades](qualification.json.gz)

All 48 historical Git-distribution counts repeated exactly on the freshly built six-arm instruction cohort. The official-distribution build used 161 fewer instructions than its recorded counterpart for every arm on every shape. The pairwise differences within that distribution therefore also repeated exactly. The receipt keeps the original and fresh counts individually. [Six-arm replay](driver.py) · [Recorded and rebuilt counts](qualification.json.gz)
