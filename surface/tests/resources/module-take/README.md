# Calling a public consuming helper

[The client](source.vive) acquires a nominal resource, pushes items and hands
it to [the library](ownerlib.vive) with `o.finish(move numbers, seed, guard)?`.
Only the library can unpack `Numbers`. It scopes the vector backing with
`using`, so returning an error value or refusing during a checked conversion
also releases the vector. The client loses the resource on both exits.

From the repository root, run the scalar observer and the component tests.

```sh
./vive run surface/tests/resources/module-take/source.vive observe 3 7 0 0
python3 -m unittest surface.tests.component.test_module_take
```

The first call returns `[0,7,0,0]`. With a final input of 1, the helper returns
`Err(0)` and the client reports `[2,0,0,0]`. The alternate
[library](ownerlib-trap.vive) refuses before the pop. The Reference reader
checks allocation counts and full release. The independent
[C observer](../../collections/vector/observer.c) checks requested bytes,
released blocks and untouched output words on refusal at O0 and O2.

## Draft observations

[CASES.json](CASES.json) retains three histories from
[take-helpers](../take-helpers/CASES.json) and two draft rejection recipes.
Their original source and provider rules are
[pinned here](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/resources/module-take).
The observers called an unsuccessful scalar export `trap`. H06 records no
machine fault. Its current Reference status is `err`.

The current tests check the corresponding visibility boundaries. Callers can
handle an inferred private error but cannot name its type, unpack the foreign
resource or dispose of it implicitly. A JSON host call to `finish` fails
with `S_ENTRY` because the input carries ownership.
