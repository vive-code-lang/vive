# Pass a Boolean argument to a generic integer function

The [library](library/source.vive) chooses the larger integer when
`prefer_max` is true and the smaller one otherwise. The two integers
must have the same type. The last argument always has type `bool`.
The [count client](client_count/source.vive) makes separate calls
with `Count` and `Secret`. Mixing them in a single call fails even
though both types admit exactly the same values.

Run the [component test](../../component/test_package_bool_auxiliaries.py)
from the repository root with a built compiler.

```sh
python3 -m unittest surface.tests.component.test_package_bool_auxiliaries
```

The test packs the generic function without summaries, removes the
library source, then checks both clients against the six independent
[histories](EXPECTED.json). The value 10 is outside `Count`. The
package runner reports `S_INPUT` and the native export returns false
without overwriting the destination. The same histories also exercise
[explicit](controls/explicit.vive) and
[generic](controls/source-scheme.vive) standalone functions.

See the [original qualification](QUALIFIED.md) for the earlier
compiler, packet revisions and replay procedure.
