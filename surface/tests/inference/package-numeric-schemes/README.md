# Call a generic integer function from an archive

The [library](library/source.vive) defines `maximum<T:integer>(a b:T):T`.
It makes no concrete calls. Each client chooses its own types for `T`.
For example, the [count client](client_count/source.vive) uses both its
public `Count` and its private `Secret`. Their bounds are identical.
One call must still pass arguments of the same type. For a
[mixed call](controls/mixed-nominals.vive), the diagnostic names both
`Count` and `Other`. Pass `b` directly to keep both arguments as
`Count`. If you have an `Other` value, `Count(value)` checks the
conversion.

From the repository root, pack the library and run an isolated client.

```sh
samples=surface/tests/inference/package-numeric-schemes
work=$(mktemp -d)
cp -R "$samples/client_count" "$work/"
./vive package pack "$samples/library" --cache "$work/cache" --no-summaries -o "$work/scheme-library.vpkg"
./vive package run "$work/client_count" --cache "$work/cache" --entry client.run_private --inputs '[2,5]'
```

You get `{"status":"ok","result":5}`. The
[dependency](client_count/vive.toml) names the artifact. The generic
definition travels with it, even when the producer omits optimization
summaries. You can remove the temporary directory when finished.

## Replace the implementation

```sh
python3 -m unittest surface.tests.component.test_package_numeric_schemes
```

The [test](../../component/test_package_numeric_schemes.py) packs the
maximum, substitutes the [minimum](controls/library-min.vive), then
restores the maximum. It reuses the cache and archive paths with the
producer offline. On each pass it checks both clients against the
[original cases](EXPECTED.json). Invalid arguments produce `S_INPUT`
on the typed command. A native call returns false without changing
the destination or its neighbors.

The [joint client](joint/source.vive) links both clients as objects.
It returns 260 for the original provider. A
[private function](controls/private-scheme.vive) stays private even if
its body is included. A generic function may take an
[additional Boolean](controls/non-all-T.vive) or have a declared
[effect allowance](controls/with-effect.vive). It must resolve every
[called function](controls/free-helper.vive), even before a client
requests an instance.

See the [package reference](../../../../core/design/packages.md) for
required definitions and optional bodies. The
[earlier qualification](QUALIFIED.md) records the source forms and
restrictions at its own revision.
