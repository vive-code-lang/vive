# Reproduce a difference in a public caller

Use `./dev consumer` while editing a port. It rebuilds the selected provider
and exercises its caller. A comparison that finds a mismatch saves the input
and reports the first difference. Use `./dev replay` to run that input against
existing builds or to find a shorter input with the same symptom. Run the
commands below from the repository root.

## Capture a GraphQL request

The native DefraDB service uses the same planner as the C client
`point-probe`. With [the Core toolchain](../core/README.md#try-it), Python
3.11+ and Clang, build the client **before editing**. Keep this shell open so
the paths remain available.

```sh
./dev build nativeC
work=$(mktemp -d)
stock="$work/reference"
candidate="$work/candidate"
case_dir="$work/case"
./dev consumer defradb plan --build "$stock"
```

This checks the plan against an independent model of flat `Book` selections.
After editing, use that saved `point-probe` as the reference for a specific
query. The following command rebuilds the candidate and asks both clients to
open and validate the same plan.

```sh
./dev consumer defradb plan --stock "$stock" --build "$candidate" \
  --query '{Book{a:year m:_docID q:title z:_deleted}}' --capture "$case_dir"
```

On agreement, the report includes `"qualified": true`, `"cases": 1` and
`"reference": "stock"`. On a mismatch, the report includes `capture` and
`first_difference`, and the runner writes `case.json` in the capture
directory. For example, a difference at `fields[2].source.ownership` from
`input` to `external` means the name points outside the encoded plan
buffer passed to `point_plan_open`. The probe checks the address as well as
the field text. [C client](defradb/tests/integration/point_plan.c)

Omit `--query` for the comparison suite, which includes document IDs,
windows and invalid queries. Omit both `--stock` and `--query` to use the
independent model. Without `--capture` the first mismatch gets a fresh
directory under system scratch. [Service and plan probe](defradb/natural_rest_server/README.md#check-a-graphql-point-plan-while-editing)

## Capture an FFmpeg operation

Use a stock FFmpeg build and a separate build configured with the provider
you are editing. Set `stock` and `candidate` to their absolute **build
directory** paths. [Configure a Vorbis build](ffmpeg/vorbis/README.md#build-and-iterate) · [Combined build](ffmpeg/upstream/media.md)

```sh
./dev consumer ffmpeg vorbis --stock "$stock" --build "$candidate"
```

This encodes a short stereo transient, then decodes and parses the stock
Ogg output with both builds. Add `--samples DIR` to parse and decode a
clip from the FATE sample tree. A decode mismatch can identify the frame,
sample, channel and both floating-point bit patterns. Set `case_dir` to the
directory printed with the mismatch. [Full Vorbis comparison](ffmpeg/vorbis/README.md#qualify)

The feature name selects the comparison. For example, use
`aac-encoder-twoloop` to compare quantizer decisions during five registered
encoder runs. `format-context` and `url-registry` compare output lines from
C clients with built-in requests. The FFmpeg consumer needs `--stock` and
a provider with a registered observer to **compare** results. With only
`--build`, it rebuilds the provider and inspects callers. [AAC probe](ffmpeg/aac/encoder/twoloop/tests/search.py) · [Fixed-request clients](ffmpeg/upstream/registered_client.py) · [Consumer driver](ffmpeg/upstream/consumer.py)

## Replay and reduce

Once you have a case, reuse the same reference and candidate build paths.
For a case captured against the independent `Book` model, omit `--stock`
from each command. The capture holds the adapter name, settings, input bytes
and original first difference. Replay uses the adapter in your checkout and
the supplied builds. Fixed-request clients get their requests from the
client source.

```sh
./dev replay "$case_dir" --stock "$stock" --build "$candidate"
```

Exit 0 with `"first_difference": null` means agreement. Exit 1 gives the
difference between the builds you supplied. Exit 2 reports an invocation or
probe error. If the original mismatch still reproduces, reduce it in a
separate directory.

```sh
small=$(mktemp -d)
./dev replay "$case_dir" --stock "$stock" --build "$candidate" --reduce "$small"
```

Reduction exits 0 after saving the best case it found, which still exhibits
the mismatch. The planner drops selections and aliases, tracking field names
and both values as indices shift. AAC drops whole input frames. Vorbis tries
playable prefixes. Fixed-request clients have no external input to shorten.

After each edit, rebuild and recheck with `--case` on the matching consumer.
For a GraphQL case captured against a reference probe, run the following.

```sh
./dev consumer defradb plan --stock "$stock" --build "$candidate" --case "$small"
./dev replay "$case_dir" --stock "$stock" --build "$candidate"
```

For Vorbis, use `./dev consumer ffmpeg vorbis --stock "$stock" --build
"$candidate" --case "$small"` before replaying the original. Test the wider
suite after both inputs agree. Keep captures in scratch because they include
the original media or query. For a handoff, preserve the build revisions and
settings with the case. When the failure is isolated to one checked
procedure, the optimizer workbench can capture its admitted program,
arguments and independent expectation. [Artifact guide](../docs/artifacts/README.md) · [Optimizer workbench](../core/tools/optimizer.md)

## Register a comparison

1. Call the production API on a supplied input. Compare the complete
   output and the observable effects of refusal. Use `first_difference`
   for named fields and ordered sequences or construct a `Difference` for
   a binary format.
2. On a mismatch, save the exact input and settings with `save_case` or
   `report_failure`. Implement `replay(stock_build, build, case, *, reduce=None)`
   using `run_case` with the same comparison. Propose shorter inputs in valid
   units and identify the symptom that reduction must preserve.
3. For FFmpeg, register the module implementing `focused` and `replay`
   as `Package.observer`. Use the package feature as the capture's adapter
   name so the replay dispatcher finds the same provider.

See the [shared operations](../core/tools/observations.py), [dispatch](replay.py),
[planner implementation](defradb/tests/integration/point_plan.py) and
[reducer test](../tests/test_observations.py). Run the reducer test with
`python3 -m unittest discover -s tests -p test_observations.py`.
