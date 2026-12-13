# Release the buffer and return the late duty

The [typed client](finish.vive.in) calls its private `split` function, which
returns the buffer and a late acknowledgement on success. The caller sets
`observed` to 777. Its `sample` helper exchanges that word with the first
buffer element. Both helper exits lead to the same release. Keeping the
indexed edit in the helper lets the caller handle refusal after `split`
has consumed the original read.

The caller returns the observed word and the outstanding `LateAck`. On a
stale target, `split` refuses before moving the buffer to its caller. That
edge returns the original operation through `! both`. The target receipt is
spent on both edges.

## Replay

Run the [split receiver](../split/README.md#replay-the-independent-receiver).
It includes the [direct](direct.vive) and [compact](compact.vive) physical
controls, the [full-width word cases](words.json), and the
[output permutations](ordering.json). The named [receiver](ordering-forward.vive.inc)
must report 1020 even when the late duty comes before the two words.
A helper that retains the live backing and duty runs on both ordinary exits.

The following commands check the original refusal cases. Build the tools
at the specified revision and choose new output directories.

```sh
python3 surface/tests/operations/source/check.py --core-tools-built-from HEAD --artifacts /tmp/body-neighbors \
  --corpus surface/tests/operations/composition/rejections.json
python3 surface/tests/operations/source/check.py --core-tools-built-from HEAD --artifacts /tmp/body-compact \
  --corpus surface/tests/operations/composition/compact-rejections.json
```

See the [pre-1.0 admission record](ADMISSION.md),
[source comparison](SOURCE.md) and
[original test commands](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/operations/composition)
for the earlier braced forms and their saved observations.
