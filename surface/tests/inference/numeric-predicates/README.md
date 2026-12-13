# Return a Boolean from a generic comparison

The [library](library/source.vive) compares integers of the caller’s
type `T`. Its result is always `bool`. A false result is an ordinary
success. For a numeric result, the
[count client](client_count/source.vive) converts it to `Bit`,
a domain containing 0 and 1.

From the repository root, compare the same arguments both ways.

```sh
samples=surface/tests/inference/numeric-predicates
work=$(mktemp -d)
cp -R "$samples/client_count" "$work/"
./vive package pack "$samples/library" --cache "$work/cache" --no-summaries -o "$work/predicate-library.vpkg"
./vive package run "$work/client_count" --cache "$work/cache" --entry client.direct --inputs '[2,3]'
./vive package run "$work/client_count" --cache "$work/cache" --entry client.run_same --inputs '[2,3]'
```

Both calls succeed. The first returns JSON `false`, the second returns
0. You can remove the temporary directory when finished.

In this package’s C interface, the function returns a Boolean call
status and writes the result to a `uint64_t *`. A successful comparison
writes 1 for true or 0 for false. An input outside `Count` returns false
and leaves the result destination untouched. The typed command rejects
that input before the call.

## Choose the operand type

The predicate’s result gives no evidence about `T`. The
[untyped integer literals](controls/ambiguous-literals.vive) 1 and 2
default to `word`. When [no input supplies a type](controls/only-bool-auxiliary.vive),
supply it explicitly, as in `flag<u8>(true)?`.

In the [width example](controls/lexical-width.vive), a domain and a
type parameter share the name `Bool`. The two conversions to `i16`
determine the type of the comparison. The enabling flag and result
have type `bool`.

```sh
./vive run surface/tests/inference/numeric-predicates/controls/lexical-width.vive --entry run --inputs '[1,255]'
```

The signed difference is −254, so the result is true.

A [match](controls/match-anchor.vive) can infer `bool` from two different
predicates. Here the payload and limit give both calls type `Count`.

## Replay the cases

```sh
python3 -m unittest surface.tests.component.test_numeric_predicates
```

The [test](../../component/test_numeric_predicates.py) compares the
[eight original cases](EXPECTED.json) using imported, private and
concrete functions, then places the producer offline and runs two
archive clients. The [direct Boolean cases](DIRECT_BOOL.json) cover
success with each truth value and an invalid input.

The [earlier qualification](QUALIFIED.md) and
[transport correction](TRANSPORT_CORRECTION.md) describe their original
source forms and tools.
