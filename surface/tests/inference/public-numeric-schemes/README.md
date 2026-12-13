# Import an integer function

The [library](numeric_library.vive) makes `maximum<T:integer>(a b:T):T`
public. A caller supplies one integer type for both inputs and the result.
The type parameter `T` takes precedence over the library’s domain named
`T`. The library also defines `adjust`, whose second input always has type
`Offset`.

From the repository root, run the two clients.

```sh
examples=surface/tests/inference/public-numeric-schemes
./vive run "$examples/client_a.vive" --entry run_choose --inputs '[false]'
./vive run "$examples/client_b.vive" --entry run_hidden --inputs '[0,2]'
```

Both calls return 2. In [the first client](client_a.vive) the result type
`Count` determines the types of the literals 1 and 2. In
[the second client](client_b.vive), the conversion to the private type
`Hidden` checks each argument. The library can compare those values
without importing the client or publishing its private type.

## Check one body across callers

```sh
python3 -m unittest surface.tests.component.test_public_numeric_schemes
```

The [tests](../../component/test_public_numeric_schemes.py) compare the
[original results](CASES.json) through Reference and both C interfaces.
The [first](controls/client_a.vive) and [second](controls/client_b.vive)
controls implement the same operations with concrete types. The edit test
changes the maximum to a minimum. An earlier client edit is now stale,
even though the library’s public signatures are unchanged.

The library checks names and scopes before it has any callers. Some
requirements depend on the eventual type. For example, `deferred`
returns 1. A caller can select `Byte`, but a domain starting at 2 cannot
store that result.

To check the imported body after specialization, run

```sh
./vive coverage surface/tests/inference/public-numeric-schemes/client_a.vive run_adjust
```

The `sourceProgram` report uses the function’s type parameter for `T`.
It follows the selected `Byte` instance and retains the provider’s
`Offset`. In `adjust`, `sourceFramed` checks the fault paths for
`T(extra)` and the addition. Every `Offset` fits `Byte`, but the sum
can exceed 255.
See [proof coverage](../../../../core/design/checked-declarations.md#check-proof-coverage)
for what this result establishes.

To return a Boolean independently of the operand type, write an
[integer predicate](../numeric-predicates/README.md).

For examples with a different visibility boundary, see a
[private function](../private-numeric-generics/README.md) or an
[archived definition](../package-numeric-schemes/README.md). The
[earlier qualification](QUALIFIED.md) and [original contract](CONTRACT.md)
record the source and tools at their own revisions.
