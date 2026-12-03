# Historical measurement fields

Use this census to trace a number back to its original Git object and the operation that produced it. The [field records](fields.jsonl.gz) identify the source, and the [receiver index](receivers.json) explains how each observation was classified. The study IDs and coverage decisions refer to the [frozen catalog](https://github.com/vive-code-lang/vive/tree/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks). For a new comparison, start at the [current suite](../../README.md).

From the repository root, reconcile the checked-in records with the published counts.

```sh
python3 benchmarks/coverage/history/audit.py
```

The JSON report includes `numeric_observations` (7,187,605) and `markdown.numeric_tables` (1,361). [Reproduce the counts](#reproduce-the-counts) explains how to extract them independently from the original Git objects.

## Sources and classifications

The census covers 7,168 commits reachable from 124 frozen Git tips. Of these, 6,036 are reachable from the cutoff commit on canonical `main`. Historical receipts call this ancestry “public source.” The retained research refs supply the other 1,132 commits required for a complete scan. [Canonical cutoff c6014b6e7](https://github.com/vive-code-lang/vive/commit/c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd) · [Frozen Git tips](heads.json) · [Historical measurement guide](../../README.md#historical-performance-evidence)

The frozen native results compare four arms on 2,113 inputs across the M5 Max and Xeon 8573C. The workdir audit covers 428 reservations, while the private board audit follows its own posts and attachments. Each has a separate denominator from the numeric Git census. [Complete native results](../../results/2026-11-02-history/native-catalog/README.md) · [Per-module comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/native-catalog/native-module-comparisons.tsv) · [Workdir receivers](workdir/README.md)

The census reads every numeric field of the original JSON, JSONL, CSV and TSV blobs, including compressed records. It includes the declared Callgrind events, per-position and callee costs, original time/size logs, and supported files inside retained archives. Each Git blob is scanned once even when a move or copy gives it several names. Every array element is read. The reader preserves seven headerless data files and both distinct pairs of FIFO quartiles. The PNG raster summary contains paired quartiles, while the multi-export list is an input manifest. [Counts](summary.json) · [Original table layouts](table-decoder-receipt.json)

A line in `fields.jsonl.gz` identifies a Git blob, its paths and commits, and the archive member when applicable. A measured field gives its nested key path, metric, numeric observation count and one or more receiver indices. `[]` denotes an array. When a numeric dictionary key or Git revision appears as `{id}`, the same record lists its literal field paths and counts under `original_key_paths`. Event labels distinguish mixed receipts such as compilation, packet decoding and operation timing in the same file. The receiver index names the coverage status, reason, study IDs and owner. Source rows also record related native cases. [Field records](fields.jsonl.gz) · [Receiver index](receivers.json) · [Reviewed field decisions](reviewed-fields.json.gz)

| Status | What the reader can establish |
| --- | --- |
| Original event on bounded input | A registered study executes the original operation or product boundary on a documented input. The scope in HISTORY and the study record describes changed sizes or reconstructed products. |
| Original source recount | A registered counter reads the original source, declaration, edit chunks or retained submission using the named accounting method. |
| Bounded representative | A live study observes the same kind of quantity in a related operation. The evidence join alone cannot establish equal implementation, input, setup or process boundaries. |
| Native operation proxy | A native case times related code. A separate original process or callback still has its own historical measurement. |
| Archive regrade | A command reads the retained observations and recalculates or checks the reported result. |
| Archived specific input | The source table preserves the measurement, and the original input has not been recovered. This status applies to 20 FFmpeg refusal-spelling values in the frozen Git census. |
| Original agent telemetry | The historical run recorded provider tokens or request latency. A grading replay uses the captured trial without making a new model request. |
| Checkpoint or derived restatement | A checkpoint repeats an earlier measurement, or a source table derives a count, ratio or summary statistic from the original observations. |

The numerical denominator includes case dimensions, output lengths, media timestamps, correctness and admission counts, and benchmark settings. These are reported as exclusions or qualification observations, apart from measured performance and source cost. Pre-cutoff benchmark validation runs retain their qualification status here. The dated native suite reports its own timed comparisons. New suite samples and new GitHub issue metadata are outside the frozen history. An original workdir citation records a separate external source. Its presence does not add its contents to the Git-blob denominator. [Original external receipts](external-receipts.json)


## Reproduce the counts

For a fresh extraction, use a checkout with all 124 [frozen tips](heads.json) and their reachable objects. The scanner writes its raw Git log, extracted fields and per-format counts to a scratch directory. From the repository root, select the scan that matches the history available locally.

| Available history | Command | Output |
| --- | --- | --- |
| All 124 tips | `python3 benchmarks/coverage/history/audit.py --rescan /tmp/vive-history-fields` | Extraction from 7,168 commits, checked against the original summary |
| Ancestry of the canonical cutoff | `python3 benchmarks/coverage/history/audit.py --rescan /tmp/vive-history-canonical --public-only` | Separate extraction from the 6,036 commits through `c6014b6e7` |

See the [audit driver](audit.py) and [field extraction](source_fields.py) for the exact inputs. For a specific receipt, follow its [field record](fields.jsonl.gz) to the [reviewed decision](reviewed-fields.json.gz).

## Field reviews

The seven-row refusal-spelling table uses its original `path` column as the case name. This preserves which proposed files survived when token counts, removed labels, added refusal sites and saved bytes share a column.

Wins, losses and faster or slower trial counts have their own field review. It covers 448 timing or strategy-selection outcomes and 587 copies of the Surface context-format loss count. These fields count comparisons and retain the original clock or source-account context. [Reviewed comparison counts](unit-review.jsonl.gz)

The seven cumulative FFmpeg releases contribute 162 complete file-size observations. Initial source builds reproduced 120 sizes, and held relinks reproduced 18 more. The remaining 24 files were each 4,096 bytes larger. Their original and fresh sizes, build controls and source fields are recorded individually. Four release inventory editions repeat 186 of the original sizes for 60 distinct images. [Field-level differences](unit-review-summary.json) · [Source-built release programs](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/studies/ffmpeg/combined_release_footprints/RESULTS.md)

The maintained suite’s qualification clocks, fresh samples, issue metadata and independently cited source-host reservation index have different denominators. The external-receipt index lists the original workdir sources used by the historical observers. A recovered original receipt can identify an input, recorded clock, or functional qualification. Its contents are counted outside the Git-field census.

Three original mutable-slice README tables publish 44 marked guest-instruction counts across nine predicate shapes, six endpoint shapes and seven fixed-width traversals on 65,536 words. Their scan-direction comparison adds two predecessor counts and repeats two selected cells. Both marked region studies reproduce the original grids. These Markdown observations have a separate denominator. [Original table rows](supplementary-receipts.json)

The quantitative Markdown survey reconstructs every table in the 5,510 frozen source blobs and indexes numeric tables by Git revision, file, line, header and surrounding heading. Its 7,216 source-version appearances produce 1,361 distinct numeric table definitions at 507 paths. Of these, 729 have a metric column, a metric row or unit, or nearby measurement language. Another 632 contain unlabelled numbers. Setup dimensions, media timestamps and repeated summaries all occur here. These counts describe documents and do not add trials to the structured-data denominator. Reproduce the index with `python3 benchmarks/coverage/history/markdown.py --out /tmp/vive-history-markdown`. [Markdown source index](markdown-tables.jsonl.gz) · [Original receipt references](markdown-references.jsonl.gz) · [Executable observers and boundaries](markdown-receivers.json)

The separate native evidence includes five defined function extents and their offsets from the original GNU nm files, plus three source-specific Clang text sections. The three 524-byte sections are byte-identical. The original CABAC archive holds 166 syntax transcripts with 40,421 qualification values in JSON and labeled integer rows under the `.counts` suffix. These transcripts show which real decoder contexts were exercised. The original uninstrumented CABAC child timings also appear in the native-output review. [Native and syntax evidence](supplementary-receipts.json)

The frozen suffix review found no GNU-time or native-section measurements in the archived 4,328 `.out` and 4,352 `.err` streams. The HTML subtitle outputs record observed packets, diagnostics and refusals. The eight saved linker maps establish which providers the qualification binaries linked. Among numeric-looking strings outside the accepted quantity syntax, 146 unit-shaped strings at 24 field paths were original hashes, hexadecimal masks, commit IDs or raw floating-point bit patterns.

## Native child output

The output survey read 4,574 original structured JSON and JSONL units. It checked job records for one to five integer outputs, labelled clock values and encoded timing objects. The 119 matching files contain 85,299 records across 121 source and output forms. Their producer prints 77,239 nanosecond intervals. Of these, 27,715 equal a numeric duration in the same job, and 31,656 match the duration in a sibling timing table. The other 17,868 intervals are read from the child output. The original tables sometimes store the one-call expected digest while the child prints the digest accumulated over a batch. The per-source review separates elapsed-value matches from elapsed-and-digest matches.

The survey also records 8,016 qualification outputs, eight encoded Bend compiler results that match the numeric case observations, and 36 native tree-search outputs that match the visited-node and comparison columns in the original table. The shared-iteration study contains 1,782 original child intervals and another 180 in its confirmation tape. The raw output survey has its own denominator because an output string is a separate representation of an operation. The original Git scalar counts still include each numeric leaf at its recorded path. [Output source index](transcript-sources.json.gz) · [Per-file matches](supplementary-receipts.json)



## Source-defined units and original tables

The structured census contains 7,187,605 numeric occurrences across 5,731 original source units. The table audit read every header in 873 tabular units at 701 source paths. Seven genuine headerless receipts needed their original field names and one FIFO table used repeated quartile headings for two different comparisons. The eight corrections add 3,122 numeric occurrences to the original generic read. [Per-table counts and fields](table-decoder-receipt.json)

The source-defined field review records why each numeric selection measures elapsed time, an operation, an artifact, an input or a qualification condition. A numeric field can appear in more than one survey. The summary counts its original values once when reporting the combined total. [Survey totals](unit-review-summary.json) · [Source, field and observer decisions](unit-review.jsonl.gz)
