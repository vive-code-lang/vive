# Specialize a private integer function

In the [example](candidate.vive), `max<T:integer>(a b:T):T` compares two
values of the same type. The calls from `run_count` and `run_twin` use
different types even though both admit 0 through 2. In `run_literals`, the
declared result `Byte` supplies the type for the two literals.

Run these examples from the repository root.

```sh
examples=surface/tests/inference/private-numeric-generics
./vive run "$examples/candidate.vive" --entry run_literals --inputs '[]'
./vive run "$examples/arithmetic/candidate.vive" --entry run_wide --inputs '[2]'
```

The first call returns 33. The second exits 1 with `{"status":"trap"}`.
In [that function](arithmetic/candidate.vive), `bump(2)` exceeds
`Count.max`. Converting its result to `Word` cannot repair the failure.

## Replay the cases

```sh
python3 -m unittest surface.tests.component.test_private_numeric_templates
```

The [test](../../component/test_private_numeric_templates.py) runs each
generic program and its separately typed control against the original cases.
It compares Reference, pointer exports and value exports. The
[auxiliary arguments](auxiliary/candidate.vive) keep their own types. The
[match](../numeric-template-matches/candidate.vive) checks both arms for every
concrete caller. An out-of-range argument is a JSON input error before the
function runs. Native exports return failure and preserve the pointer
destination.

The editor test changes the single private comparison to select the minimum.
It replays the [edited results](normal-tools/CASES.json) for all three
domains, rejects a stale edit and restores the original body.

The [earlier qualification](QUALIFIED.md) used a separate specialization
mechanism and different syntax. Its measurements belong to the cited
revisions.
