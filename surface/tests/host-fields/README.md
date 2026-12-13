# Checked host field projections

Use [reads.vive](reads.vive) when changing how Surface reads a borrowed host
record. Each evaluation of `Count(row.value)` checks the word against
`2..=17`. The field `row.ready` has type `bool`. The ordering entries import
their schemas from the [Core provider](../../../core/bench/defradb-ordering/host.vive).
See the [host data specification](../../spec/SPEC.md#host-data-and-foreign-calls).

After `./dev build`, run these commands from the repository root.

```sh
./vive run surface/tests/host-fields/reads.vive --entry row_repeated \
  --inputs '[{"value":7,"ready":true},true]'
python3 -m unittest surface.tests.component.test_host_fields
python3 surface/tests/host-fields/check.py
```

The example returns 15. The component suite runs 60 fixed input rows against
the Surface file and exported Core. JSON supplies a snapshot at each root.
The [native replay](check.py) needs Clang and Rust. It calls the generated
safe binding for the same rows and eight additional callback histories. The
[Rust observer](callbacks.rs) checks the order of projected fields, including
reads that change between calls. A failed cast or out-of-bounds read yields
`status: "err"` and a null result, or `None` in Rust. The historical tables
label these refused evaluations `trap`. Successful false remains a value.

| Change | Companion corpus |
| --- | --- |
| Follow an intermediate record | [Nested paths](paths/README.md) |
| Read a length, index an element or compare text | [Slices](slices/README.md) and [text](text/README.md) |
| Select a field once on entry | [Captures](captures/README.md) and [indexed captures](captures/indexed/README.md) |
| Combine reads into an ordering decision | [Direction policy](policy/README.md) and [ordering controls](../host-ordering/README.md) |

## Historical observations

The [contract](CONTRACT.md) and [independent cases](CASES.json) distinguish
skipped, single and repeated reads. Fourteen static rows have Reference and
native observations. Two additional histories use a stateful Rust getter.
When it returns 2 and then 7 and `ready` is true, `repeated` returns 10.
When it returns 2 and then 18, the second conversion fails before the Bool
read. The observer resets between safe and raw calls. Count histories
separately from observations and callback events separately from machine
loads. The [Reference addendum](REFERENCE-SHAPE-ADDENDUM.md) describes the
static observer and its original failures.

## Historical ABI and test adoption

The Rust host entry returns a struct by value. On failure the safe binding
returns `None`, and the raw carrier contains a false status and an inactive
zero word. The original expectation about a sentinel assumed a caller-owned
result pointer. The [ABI review](ABI-REVIEW.md) and [adoption record](ABI-ADOPTION.json)
document the adjustment. Consult the [API review](API-REVIEW.md) and
[diagnostic review](DIAGNOSTICS.md) for compiler-side expectations.

## Original qualification

The original [candidate](candidate.vive), [provider](provider.vive) and
[runner](runtime.py) belong to the revisions in the
[release packet](EVIDENCE-20261112.md). It preserves the input tapes, raw
observer diffs and failures. For the earlier results and exclusions, see the
[original report guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/host-fields/README.md).
