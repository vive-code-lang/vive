# Return a buffer while an acknowledgement is still due

An owned read can complete before its cancellation is acknowledged. In the
[typed client](../composition/finish.vive.in), `split` checks the target
receipt. It consumes the receipt on either exit.

| Exit | Places returned to the caller |
| --- | --- |
| Success | The buffer and a `LateAck` anchored to the original slot |
| Refusal | The original `Read<Both>` anchored to that slot |

The slot itself stays borrowed. Releasing the buffer cannot discharge the
late acknowledgement. Compare the [role table](../source/roles.json) and the
[scripted provider](../../../../core/bench/resource/owned-read/protocol.vive).

## Private source forwarding

`split` is a private function with two `take` inputs. Its `! both` result
returns the original operation on refusal. It invokes `target_first` with
the literal `value: 0`. That literal requires a checked read-only parameter.
[All eleven forwarders](../source/forward.vive) show the other operations.
The [completion body](../composition/README.md) uses the returned buffer
before passing the late duty back to its caller.

## Replay the independent receiver

Build the [Core tools](../../../../core/README.md) and run from the repository
root. Choose new directories for generated files.

```sh
python3 -m unittest surface.tests.component.test_operation_forwarding surface.tests.component.test_operation_body_units
python3 surface/tests/operations/split/control.py --artifacts /tmp/split-read
python3 surface/tests/operations/source/check.py --core-tools-built-from HEAD --artifacts /tmp/split-neighbors \
  --corpus surface/tests/operations/split/rejections.json
```

The [driver](../composition/driver.vive.inc) lives in the provider's test
module so it can issue receipts. It retries a stale target, retries a stale
acknowledgement, and closes the next permit if the generation can advance.
The [C observer](observer.c) counts allocations and releases and reads the
released word. With allocation denied, the five result sentinels must stay
unchanged. The [independent cases](cases.json) give the expected words and
identify exactly which inputs detect each wrong policy. The receiver compares
Reference with native execution and saves both transcripts. Set `CC` and
`CFLAGS` to select the native profile. This scripted test does not bind a
receipt to a real device.

The [direct](direct.vive), [literal](direct-literal.vive) and
[compact](compact.vive) physical controls run against the same receiver.
The [earlier experiments](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/operations/split)
document the pre-1.0 candidate sources and their original commands.
