# Record-valued matches

A match can produce a copyable record, including a nested record. Each arm
must produce the same declared record type. The result holds a snapshot of
the fields at the time that arm runs. [Expression match rule](../spec/SPEC.md#s-outcome-021) · [Complete module](../tests/record-match-value/candidate.vive)

```vive
pub run_pair(gate:Gate,fail:Gate)->Score {
  outer := Pair(2,9);
  picked:Pair := match probe(gate) {
    Ok(value) => outer;
    Err(error) => Pair(7,safe(3,fail));
  };
  outer = Pair(9,2);
  return Score(picked.left)*10+Score(picked.right);
}
```

When `gate = 0`, the selected arm copies `outer` and the function returns 29
even after the assignment to `outer`. With `gate = 1`, the function calls
`safe`. A successful call yields 73. If its guard fails, the function traps
before publishing `picked`. [Recorded executions](../tests/record-match-value/QUALIFIED.md)

To exercise the snapshot case, build the [compiler tools](../../core/README.md#try-it)
and run the full module from the repository root. Its other entries declare a
marker operation, so the module needs the supplied Core library at admission.

<!-- vive:run -->
```sh
./surface/vive run surface/tests/record-match-value/candidate.vive \
  --core-library surface/tests/modules/owning-call-arguments/trace/reference.vive \
  --entry run_pair --inputs '[0,1]'
```

```json
{"value":29,"status":"ok"}
```

The word lowering reserves one vacant slot per leaf in the record. Each
selected arm computes and checks the complete record in its own lexical
scope, then writes the leaves before continuing. A copyable result can also
be computed while a resource is live if its required cleanup is the same
on each path reaching the join. [Join implementation](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Aggregate.lean) · [Record beside a live resource](../tests/resources/record-match-sites/QUALIFIED.md) · [Tagged results](../tests/outcome-match-value/QUALIFIED.md)

[Earlier design and implementation notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/record-match-values.md)
