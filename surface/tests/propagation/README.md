# Invocation and stored errors

In the [program](program.vive), `choose` can refuse with a code. The two arms of `match try choose(..)` in `direct` turn those outcomes into a stored `Result`. Calling `direct(..)?` preserves that tag. Callers can match an `Err` and recover, even when its payload is zero. [Read the rule](../../spec/SPEC.md#s-result-005).

From the repository root after building Vive, run the focused examples and the full replay with the pinned Lake and a C compiler that supports address and undefined-behavior sanitizers.

```sh
python3 -m unittest surface.tests.component.test_propagation
work=$(mktemp -d)
python3 surface/tests/propagation/replay.py --lake lake --cc gcc \
  --artifacts "$work/artifacts" --report "$work/report.json"
```

The [independent oracle](oracle.py) covers 337 calls. The runner adapts the original three input words to a Boolean and two nominal integers. Each successful call publishes a tag and payload. Invalid inputs and checked overflow refuse without changing the caller's output words. The historical oracle calls both cases `trap`. The native transport also checks for absence of a machine fault.

The report includes Reference, C at O0 and O2, and a sanitizer build. It checks that an altered tag and an edited expression change the observed results. The scalar caller also runs through 24 fixed executable inputs.

The [draft value examples](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/propagation) used `?` to unwrap a stored result. Their [rejection controls](rejected.json) describe that retired syntax. The [migration suite](../../../tests/migration/run.py) checks the rewrite of those callers.
