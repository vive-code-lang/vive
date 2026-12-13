# Keep the operation and cleanup results separate

In the [example](outcomes.vive), `combine` selects one of four
alternatives. The flags choose which steps failed. A zero error
value remains a legitimate cause.

| Flags | Result | Payload |
| ---: | --- | --- |
| 0 | `Ok` | Operation value |
| 1 | `Read` | Operation error |
| 2 | `Cleanup` | Cleanup error |
| 3 | `Both` | Operation error, then cleanup error |

```sh
./vive run surface/tests/structured/outcomes.vive combine 3 41 53
```

The result is `{"tag":"Both","payload":[41,53]}`. The [three-cause
example](three-causes/README.md) extends the policy to two cleanup
results. Both examples take stored values. To exercise the release
of a resource, see the [cursor protocol](../transitions/outcomes/README.md).

## Distinguish a constructor from a procedure

When the receiving type is a variant, a matching case name takes
precedence even if the application ends with `?`. An inferred local
may have no receiving variant. If the case and a procedure have the
same name, use `Test.Count(n)` to construct the case or
`invoke Count(n, value)?` to call the procedure. These spellings keep
their meaning when you change the destination.

## Check the outcomes

After building Vive, run

```sh
python3 -m unittest surface.tests.component.test_structured
CC=gcc python3 -m surface.tests.structured.replay
```

The [observer](observer.vive) writes the selected tag and the active
payload. It writes zero for unused positions. The [oracle](oracle.py)
provides 624 independent inputs. Nine [holdouts](holdouts.json) cover
later payload checks, nullary cases and a numeric conversion. Two
scalar calls inspect a boolean switch. Four deliberate source edits
exchange or lose causes, alter padding or change a payload.

Reference checks the words, refusal, faults and remaining elements.
C checks pointer and returned-struct layouts at O0, O2 and with
address and undefined-behavior sanitizers. The observer's padded
words make no claim about the variant's internal storage.

The [earlier guide](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/structured/README.md)
records the original implementation, limits and measurements.
