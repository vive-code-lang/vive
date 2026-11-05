# Native result ABIs in a Rust CID reader and FFmpeg

The post-unification CID parser produces byte-identical objects and complete Rust readers to the pre-unification parser for both result ABIs. At the FFmpeg OBU callback, post/pre medians range from 0.990× to 1.007× across both source distributions and both seeds. These measurements run independently of the frozen 445-case native matrix.

## Rust CID reader

The original application uses Rust 1.95.0, CID 0.11.3 and Clang 18.1.3. Every reader passed the same 31,088 inputs, including 3,205 accepted CIDs and 27,883 error results. All nine original value/out-parameter instruction windows and all 18 original manual/generated binding windows reproduced on the Xeon Platinum 8573C. The following counts include the Rust reader's consumption of the result.

| Marked history | Calls | Upstream Rust | Checked out parameters | Checked value result |
| --- | ---: | ---: | ---: | ---: |
| Two genuine CIDs | 4,096 | 1,394,719 | 1,587,231 | 1,288,223 |
| Seven status inputs | 3,584 | 637,983 | 899,103 | 659,999 |
| Full mixture | 31,088 | 13,080,974 | 10,737,389 | 8,465,698 |

Two separately seeded elapsed runs retained 12 paired blocks for each history. On genuine inputs the upstream reader took 1.487–1.489× as long as post-unification value returns. On the full mixture it took about 1.64× as long. On the status-only inputs the seven-out-parameter reader took 1.114× and 1.134× as long as upstream, with paired 95% lower bounds of 1.093× and 1.127×. The value ABI was faster than upstream on those inputs.

The pointer caller passes seven writable addresses. The aggregate-return caller receives one 64-byte record. A control kept the pointer caller and compiled the same generated value body behind it. The status window took 871,455 guest instructions with a separate value call and 933,407 with that call inlined. Both variants preserved the original CID/error partition. The remaining investigation separates Rust call-site preparation from checked output writeback. [Issue #218](https://github.com/vive-code-lang/vive/issues/218)

Generated and handwritten declarations had identical marked counts at each optimization level. On the mixed input Clang O2 used 8,548,613 guest instructions and O3 used 8,465,698. Matched generated/manual elapsed medians were 0.994–1.003× across the three histories and both seeds. The two optimization levels are separate experimental arms. [CID raw comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/core/native-value-cid.json.gz)

## Registered AV1 callback

The original FFmpeg 8.1.1 release and Git sources passed 90,593 direct OBU headers. Four SDK configurations passed 616 registered filter rows, including 392 visible changes from the deliberate mutation. Both primary SDKs passed 192 file/pipe CLI routes, all of which changed under the mutation. The original five roles account for 3,080 registered and 960 CLI calls. The frozen issuers add 616 and 384 calls respectively.

Both primary SDKs reproduced every original 16-repeat instruction window. The five FATE streams took 1,199,897 guest instructions in upstream FFmpeg, 1,218,617 with the separately linked checked value export, and 1,019,897 with the locally issued checked value export. The local frozen compilers both produced 1,019,897. The corresponding R210 counts were 18,089, 18,553 and 15,529.

The original elapsed window repeats R210 262,144 times or the five FATE streams 4,096 times. Demuxing precedes the window. Each seed retained 96 quiet paired blocks, spanning four SDK/input cells and two comparison cohorts. The post-unification local checked callback took 0.807–0.879× as long as upstream FFmpeg. The bounded selector covers the same registered callback with smaller repetitions, 48 registered rows and 32 CLI routes. [AV1 raw comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/ffmpeg/native-value-av1.json.gz)

All three studies expose source preparation, correctness, instruction and elapsed selectors through the benchmark CLI. [Replay instructions](../../studies/core/resources/native_value/README.md)
