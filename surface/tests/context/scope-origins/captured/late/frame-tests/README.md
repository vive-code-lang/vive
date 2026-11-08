# Independent complete-frame controls

The sixteen literal requests, replies and fact expectations in
[MANUAL.json](MANUAL.json) come from the original manual packets. They were
sealed before the test author inspected or ran the receiver. The
[additive matrix](MATRIX.json) separately freezes 81 corruptions, eighteen
unknown-actor API checks, sixteen exact-cap positives and fresh-copy checks.
The original eight healthy and eight fault expectations remain unchanged.

Each wire must match its independently frozen complete JSON, byte count and
blob. No receiver method supplies an oracle. Unknown keys, missing fields,
wrong types, misplaced facts, framing errors and provenance substitutions must
raise the separately selected controlled refusal class; incidental Python
exceptions do not qualify. Each mutation has an unchanged positive anchor.

The [checker](check.py) binds receiver source at `210abbe03`, blob
`f422ac7dbf6c9a94d6e526332d0c8dd1eb7dae08`, and its controlled `ReceiverError`.
Root reviewed the complete source and strengthened the positive ordering anchor
to require actual byte decoding, JSON decoding and full-fact copy observations.
It will load only
verified receiver source bytes, exercise these finite data cases normally and
under optimized Python, and refuse process, network, captured-source execution,
encoding and writes during its guarded phase. Its cap-order observer covers the
selected receiver's standard byte/JSON decoder and full-fact copy paths. This is
a finite witness plus source review, not a theorem about arbitrary decoders.

This source/data checkpoint is unrun. It changes no language grammar, ownership,
Core ABI or public custody/edit authority; both specifications remain compatible.

```sh
python3 -I -S -B surface/tests/context/scope-origins/captured/late/frame-tests/check.py \
  --root "$PWD" --output /tmp/vive-late-frames-normal.json
python3 -I -S -B -O surface/tests/context/scope-origins/captured/late/frame-tests/check.py \
  --root "$PWD" --output /tmp/vive-late-frames-optimized.json
```
