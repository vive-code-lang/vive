# Checked one-hop host field projections

Use this corpus when changing how Surface reads a field of a borrowed host
record. In [the candidate](candidate.vive), `Count(row.value)` checks the word
against `2..17` each time the program evaluates the expression. The other
projection, `row.ready`, already has type `Bool`. The [Core provider](provider.vive)
supplies the nominal identity and field types. See S-LIBRARY-006 in the
[host data specification](../../spec/SPEC.md#host-data-and-foreign-calls).

The frozen cases predate [numeric read inference](../../spec/SPEC.md#s-library-018).
Dropping `Count` in the candidate lets the later use select `Wide` and
loses the `2..17` check. Write `value:Count := row.value;` to keep it.

From the repository root, after `./dev build`, check the candidate against
its provider and exercise the compiler tests.

```sh
./surface/vive check surface/tests/host-fields/candidate.vive \
  --core-library surface/tests/host-fields/provider.vive --core-query compiled
python3 -m unittest surface.tests.component.test_host_fields
```

The CLI should report `status: checked` and `core_admission: not-run`. The
component tests exercise schema selection, source diagnostics and the emitted
read sites. Use the runtime replay below for callback behavior.

| Change | Companion corpus |
| --- | --- |
| Follow an intermediate record | [Nested paths](paths/README.md) |
| Read a length, index an element or compare text | [Slices](slices/README.md) and [text](text/README.md) |
| Select a field once on entry | [Captures](captures/README.md) and [indexed captures](captures/indexed/README.md) |
| Combine reads into an ordering decision | [Direction policy](policy/README.md) and [ordering controls](../host-ordering/README.md) |

## Qualified behavior

The [contract](CONTRACT.md) and [independent cases](CASES.json) distinguish
skipped, single and repeated reads. Fourteen static rows have Reference and
native observations. Two additional histories use a stateful Rust getter.
When it returns 2 and then 7 and `ready` is true, `repeated` returns 10.
When it returns 2 and then 18, the second conversion fails before the Bool
read. The observer resets between safe and raw calls. Count histories
separately from observations and callback events separately from machine
loads. The [Reference addendum](REFERENCE-SHAPE-ADDENDUM.md) describes the
static observer and its original failures.

## Existing ABI and test adoption

The Rust host entry returns a struct by value. On failure the safe binding
returns `None`, and the raw carrier contains a false status and an inactive
zero word. The original expectation about a sentinel assumed a caller-owned
result pointer. The [ABI review](ABI-REVIEW.md) and [adoption record](ABI-ADOPTION.json)
document the adjustment. Consult the [API review](API-REVIEW.md) and
[diagnostic review](DIAGNOSTICS.md) for compiler-side expectations.

## Replay and retained scope

With the compiler tools built, Clang and Rust on `PATH`, set `LAKE` to the
absolute path of the Lake executable for [Core’s toolchain](../../../core/lean-toolchain).
The [runner](runtime.py) reads the original fixture revision from Git and
requires a dedicated directory under `/tmp`. The candidate consumes the
passing baseline report from that same directory.

```sh
out=$(mktemp -d /tmp/vive-host-fields.XXXXXX)
python3 surface/tests/host-fields/runtime.py --phase baseline --output "$out" --lake "$LAKE" &&
  python3 surface/tests/host-fields/runtime.py --phase candidate --output "$out" --lake "$LAKE"
```

Inspect `baseline-report.json` and `candidate-report.json` for the source
revision, tool versions, command statuses and observations. The original
qualification used an earlier producer. Its [release packet](EVIDENCE-20261112.md)
preserves the input tapes, observer diffs and failures. The
[original report guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/host-fields/README.md) records the full counts and exclusions.
