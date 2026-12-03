# Porting FFmpeg

Choose a public operation in FFmpeg 8.1.1 and identify the work that should run in Vive. For example, a command that decodes H.264 and writes YUV4MPEG2 exercises a decoder, a format writer and the command driver. A trace can show which callbacks ran in each stage. The result of the complete command tells you whether those stages worked together. [Command and component guide](README.md#find-a-command-or-component) · [Upstream integration guides](upstream/README.md#integration-guides)

## Full-port acceptance

Full coverage includes the three tools, seven library APIs, configured formats and codecs, errors, resource lifetimes and applicable hardware on named platforms. For one source-owned role, account for its setup, options, media operation, failures and teardown. The following records use different units of coverage.

| Question | Where to look |
| --- | --- |
| Which public registration names exist upstream? | The [role inventory](results/inventory.md) counts each configurable role/name pair once. Encoding and decoding contribute separate roles. Its review revision is printed below. |
| Which providers go into the build I’m working on? | Inspect the [provider definitions](upstream/packages/) and the [paired build report](upstream/media.md#read-the-reports). A package can serve multiple callers. |
| Which stock C function bodies did a particular build retain? | Use the [definition audit](definition-audit.md#run-the-audit). Its source queue lists candidate files by owning library and role. |
| Which comparisons passed for a combined release? | The [November 18 qualification at `451d9f652d`](checkpoints/2026-11-18/combined-988.md) records FATE outcomes, focused probes, performance and open correctness issues on M5 and Xeon. |

### Recorded role inventory

<!-- inventory-summary -->

At Vive `94d4da86`, 0 of FFmpeg's 2,304 configurable role/name pairs have cleared full-source acceptance. Matched executions reached checked code in 227 registered entries. Another 32 have qualified standalone profiles, 51 have registered implementations awaiting role-specific qualification, 5 have only documented native dispatch, and 1,989 remain unported. The three commands have partial coverage. All seven public library ABIs, four mandatory buffer filters and the full FATE matrix remain open. [Registry, tool, library and FATE inventory](results/inventory.md)

<!-- /inventory-summary -->

Query the committed snapshot from the repository root. The result names the upstream declaration, status and evidence with its review revision. For subsequent work on that role, follow the component guide and inspect the current caller and provider. [Inventory generator](inventory.py) · [FLAC decoder guide](upstream/flac.md)

```sh
python3 ports/ffmpeg/inventory.py --component decoders:flac
```

## Qualify one change

1. Name the operation, inputs, options, expected output and failure behavior. Record the FFmpeg pin and the Vive revision. Locate the adapter, the checked procedures and any path that falls back to FFmpeg.
2. For a standalone tool, run the supported command against the stock executable with the same input. For an upstream substitution, use the same public API on both builds and confirm dispatch with a call trace or a refusing worker. [Standalone tools](README.md) · [Paired builds](upstream/media.md)
3. Compare the observable behavior. For a fixed encoding, compare bytes. For encodings with multiple valid bitstreams, cross-decode both writers' files with both readers and compare pixels or PCM, timestamps and durations. Compare exit status, partial outputs and cleanup on malformed input, short I/O and allocation failures. [FLAC comparison](upstream/flac_encode.md#compare-against-stock)
4. Exercise the affected upstream tests and identify the registered calls they reach. Name the configured suite and report both make exits and target verdicts. Hardware work needs the device and backend recorded alongside the result. [FATE runner](upstream/fate/README.md)
5. Update the owning guide with the supported profile, command, expected observation, remaining native work and evidence link. Store the dated receipt with the test conditions and any failures. Link a new public entry point from the relevant guide. [Documentation standard](../../docs/documentation.md) · [Evidence storage](../../docs/artifacts/README.md)

## Measure the intended operation

Time a registered callback through the same API on both builds to measure codec cost. Time the entire command to include startup, I/O, demux and mux. Record hardware, compiler, dispatch settings, workload, timer boundaries and paired observations. The [parallel recoder study](results/recode/parallel/) timed a complete command, while the [G.711 study](results/README.md) measured AVCodec callbacks across several compiler revisions. Historical native `map` timings used the C traversal removed in Core `fc13a806`. [Native boundary](../../core/runtime/README.md)

For source-size comparisons, use frozen inputs and name the tokenizer. Measuring agent effort also requires the agent's usage, task outcome and repairs. [Authoring trials](authoring/README.md) · [Language and measurement notes](language.md) · [Earlier workload review and recoder results](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/ports/ffmpeg/PORTING.md)
