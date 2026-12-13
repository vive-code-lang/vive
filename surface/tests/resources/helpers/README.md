# Retain a file across a helper call

Follow `read(edit owner)` in the [file policy](../owned/policy.vive).
A read error produces a stored `Err`. A value outside the declared
domain refuses the call. In both cases the caller still has the file.
On refusal, `on fail` closes it. With a stored result, the caller
passes it to `finish(move owner, work)`, which closes the file and
combines the operation and cleanup outcomes.

Swapping the read and close procedures violates those exit contracts.
The [owner tests](../../component/test_owned.py) exercise both mistakes.
The [event replay](../owned/README.md) checks when the file is closed.

## Earlier qualification

The [original helper guide](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/resources/helpers/README.md)
describes the [first client](program.vive), [eight refusal probes](rejections.json)
and [generated Core controls](controls.py). Its inline and shared modes
belong to the compiler at that revision. The current event replay
reuses the [same thirteen inputs](../exit-policy.json).
