# Reproduce a difference in a public caller

Start with the smallest public operation that reaches the worker you changed. For FFmpeg, use a configured stock build and a build with the matching provider enabled. These commands rebuild the affected consumer and compare it to stock.

```sh
./dev consumer ffmpeg vorbis --stock "$STOCK" --build "$BUILD"
./dev consumer ffmpeg aac-encoder-twoloop --stock "$STOCK" --build "$BUILD"
```

The Vorbis check encodes a short stereo transient, then feeds the stock Ogg bytes to both decoders and parsers. Add `--samples DIR` for a real FATE clip. The AAC check observes each quantizer search during five registered encoder runs. It can identify a changed band before the difference reaches the output packet. [Full Vorbis comparison](ffmpeg/vorbis/README.md#qualify) · [AAC search probe](ffmpeg/aac/encoder/twoloop/tests/search.py)

Two FFmpeg probes, `format-context` and `url-registry`, use requests built into the client. Their captures identify the operation and the first differing output line. Replay runs the fixture from the current checkout. These cases have no external input to shorten.

For the DefraDB point planner, the default comparison uses an independent model of flat Book selections. Supply a reference build containing `point-probe` to test a particular query against an earlier planner.

```sh
./dev consumer defradb plan --build /tmp/planner
./dev consumer defradb plan --build /tmp/planner --stock "$REFERENCE" \
  --query '{Book{a:year m:_docID q:title z:_deleted}}' --capture /tmp/point-case
```

A mismatch reports the first differing field, its expected and actual values, and the location of a saved input. For example, `fields[4].source.ownership` changing from `input` to `external` means a field name stopped borrowing from the request buffer. The name's text can still be correct. A Vorbis decode can identify a particular frame, sample and channel and show both IEEE bit patterns.

## Replay and reduce

Use the printed directory as `$CASE`. Its `case.json` holds the exact input bytes, operation, settings and first difference. The adapter and binaries come from your checkout and supplied builds. For a DefraDB case captured with the independent model, omit `--stock`.

```sh
./dev replay "$CASE" --stock "$STOCK" --build "$BUILD"
./dev replay "$CASE" --stock "$STOCK" --build "$BUILD" --reduce /tmp/small
./dev consumer ffmpeg vorbis --stock "$STOCK" --build "$BUILD" --case /tmp/small
```

Replay prints JSON with `first_difference` and exits 1 for a mismatch, 0 for agreement, or 2 for an invocation error. Reduction requires the original symptom to reproduce and exits 0 after writing the best case it found to the separate output directory. It tries whole selections and aliases for the planner, whole input frames for AAC and playable prefixes for Vorbis. The planner follows field names and values when removing a selection changes its position. The media checks retain the exact output path. Replay the original case as well as the reduced one after a fix.

Keep captures under task scratch. They include the original media or query. Use the artifact guide if a case needs to travel with a handoff. Once the issue is down to a checked procedure, the optimizer probe can also save and reduce the admitted program, its arguments and an optional independent expectation. [Artifact guide](../docs/artifacts/README.md) · [Optimizer workbench](../core/tools/optimizer.md)

## Register a comparison

Write a probe that calls the production API with a supplied input. Project its output into named fields and ordered sequences, including the observable effects of failure. Use `first_difference` on those records or produce a `Difference` directly for binary formats. Keep the complete output comparison as the verdict. Invoke `save_case` when the probe finds a difference, then have the adapter's `replay(stock_build, build, case, *, reduce=None)` call `run_case` with that same comparison. Supply candidate inputs in valid domain units so the reducer can remove irrelevant work. For FFmpeg, set `Package.observer` to the module that defines your `focused` and `replay` functions and use its feature name in the capture. The standalone replay command looks up the same package. [Shared operations](observations.py) · [Dispatcher](replay.py) · [Point planner example](defradb/tests/integration/point_plan.py)
