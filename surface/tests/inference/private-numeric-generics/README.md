# Specialize a private integer function

In the [example](candidate.vive), `max<T:integer>(a b:T):T` compares two
values of the same type. Write `` `max`(a,b)? `` to call this function.
The calls from `run_count` and `run_twin` use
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

## Change a private copy

In [`next`](private-copy.vive), `val x:T` gives the generic function a
private copy. It increments that copy. The caller subtracts its original
read-only input from the result.

```sh
./vive run surface/tests/inference/private-numeric-generics/private-copy.vive --entry delta --inputs '[2]'
```

You get 1. Pass 3 and the increment exceeds `Count.max`. The call
returns `err` and leaves the caller's input unchanged.

## Read one argument more than once

In [`triple`](repeated-read.vive), `sum(x, x, x)?` supplies the same
integer to three read-only inputs. This works while its type is still
a parameter and through a transparent type alias. In `increment(x, x)?`,
the second parameter uses `val`, so incrementing it leaves the first
argument unchanged. Editing two arguments requires distinct places.

```sh
./vive run surface/tests/inference/private-numeric-generics/repeated-read.vive --entry times_three --inputs '[3]'
```

You get 9. Passing 4 returns `err` because 12 exceeds `Count.max`.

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

## Observe argument evaluation

The [generic caller](effectful-actuals/candidate.vive) and
[concrete caller](effectful-actuals/concrete-control.vive) use the same
[operands](effectful-actuals/operands.vive). The left operand stamps 10.
The right stamps 20 and checks a conversion, in either order. For a failed
conversion, the trace contains only 10 if the check came first. Successful
repeated calls produce 10, 20, 10, 20.

Reference uses a [pure marker](effectful-actuals/reference.vive) to check
the result. The native test substitutes the [foreign marker](effectful-actuals/native.vive),
grants that file host trust and links the [C observer](effectful-actuals/host.c).
Only the native observer records the [four traces](effectful-actuals/CASES.json).

## Change a caller in a package

In the [package example](package/bump-cache.vive) the same
`bump<T:integer>` adds one in two different domains.

```sh
package=surface/tests/inference/private-numeric-generics/package
./vive package run "$package" --entry generic_max.run_count --inputs 2
./vive package run "$package" --entry generic_max.run_byte --inputs 2
python3 -m unittest surface.tests.component.test_private_numeric_template_packages
```

Input 2 fits both domains. The first call refuses and the second returns
3. The [cache test](../../component/test_private_numeric_template_packages.py)
replaces the first caller’s `Count` with `Byte`, reuses the same package
cache and restores `Count`. Its [expected sequence](package/BUMP-CACHE.json)
is refusal, 3, refusal. The
[auxiliary package history](auxiliary/package/PLAN.json) uses an isolated
copy with `arithmetic checked` to preserve that history’s refusal policy.
It passes typed Booleans to the package command.

The archive test packs the maximum functions without optional summaries
and moves the provider directory offline. A separate package forwards
read-only `Count` and `Byte` inputs to the archived workers. Its native
exports match the [two original results](package/NATIVE-ARCHIVE.json).

To reuse the body from another file, [export an integer function](../public-numeric-schemes/README.md).

The [earlier qualification](QUALIFIED.md) used a separate specialization
mechanism and different syntax. Its measurements belong to the cited
revisions.
