# Ordinary study commands

[Browse the study index](studies.tsv). It covers all 1,253 ordinary study selections at [the measured catalog revision](https://github.com/vive-code-lang/vive/tree/68f4e52dac369708eb96b721e0c1cd45c1c5efe9/benchmarks). Each row names the operation the study observes, the operating system when recorded, the preparation used and the elapsed time for a prepared run when available. To inspect a study’s inputs and options, use `./benchmarks/bench study ID -- --help`. The [study guide](../../../README.md) describes source and tool preparation.

For example, `stdlib-prepared-string-operations` runs the original marked reverse-match operation, `ffmpeg-vc3-original-decoder` grades four complete decoded films and times one registered tall film, and `defradb-query-node-shipping` runs two complete application requests against the linked query-node programs. Each name is a selector for `./benchmarks/bench study ID`.

## Reading the times

1,082 selectors have a recorded outer invocation time. 697 prepared study/host/observer groups have a comparable median. Their medians range from 0.136 to 15.383 seconds, with a median of 1.178 seconds. Each outer time includes the launcher, the selected checks and its child processes. The study report gives the operation’s own unit, such as a paired clock, guest instructions inside a marked call, bytes in an object or a complete returned frame. A blank prepared time means the comparable outer wall was not recorded.

The [receiver table](receiver-times.tsv) gives the number of selectors and the minimum, median and maximum of their medians by entry program, observer, OS and setup. The [detailed ordinary records](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/study-defaults/normal-commands.tsv.gz) include the observed revision when known, the registered measurements, option names, source/evidence paths and the disposition of the operation. The [expanded observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/study-defaults/expanded-command-times.tsv.gz) keep earlier broader schedules, alternate scopes and controls separate. Use `gzip -dc FILE.tsv.gz` to read either compressed table.

## Recorded outcomes

The ordinary operation can run linked programs, check a source or artifact, recompute stored measurements, or combine these. 51 selectors have a deliberately retained-only ordinary observation. The [summary](summary.json) lists their exact IDs, the source and measurement categories, and the five conformance records. The matched full DefraDB deployment remains unimplemented. The historical Rust76 application observers and the Go/Rust executable footprints have narrower application and product boundaries.

A wire or admission check can reject an input before timing. The detailed rows carry the refusal and its available issue or source evidence. A hardware-specific result belongs to that OS and dispatch path. The two macOS/Linux swscale outcomes and the positive Linux scalar controls can therefore coexist in the same study’s evidence.

Counts in this index refer to study selectors and observed invocations. An original process may produce several named counter windows, and several source transfers may refer to the same physical program. Individual study reports give those separate counts.
