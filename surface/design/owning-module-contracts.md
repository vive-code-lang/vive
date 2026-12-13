# Share an owner across modules

The [box library](../tests/modules/composition/boxes.vive) uses
`pub import provider (Box, release_box as close)`. Its caller can name
`b.Box` and `b.close` after `import boxes as b`. The box still belongs
to the [provider](../tests/modules/composition/provider.vive) that
declared its opaque representation and disposer.

## Read the contract at each call

In the [client](../tests/modules/composition/entry.vive), `b.open`
returns a box. `compute` registers five such owners with `using`.
It passes `&first` and `edit second` to `b.add`. Each iteration opens
one temporary. The library closes the temporary on every exit from the
iteration. When `compute` exits it releases its own boxes in reverse
order.

Try these calls from the repository root.

```sh
dir=surface/tests/modules/composition
./vive run "$dir/entry.vive" --entry observe --inputs hex:0109 2
./vive run "$dir/entry.vive" --entry observe --inputs hex:ff 1
./vive run "$dir/entry.vive" --entry observe --inputs hex:00c8 2
```

| Input | Result of `compute` | Output from `observe` |
| --- | --- | --- |
| `01 09` | `Reply.Ok(4)` | `[0,4]` |
| `ff` | `Reply.Err(0)` after the load refuses | `[1,0]` |
| `00 c8` | Refusal because the second value exceeds 127 | No output |

Both alternatives of `Reply` are successful returns. The last call
refuses before publishing a result.

## Check native disposal

The Reference calls above check values. For native execution the host
must grant the defining provider and supply its `release_value` C
function. The [test](../tests/component/test_composable_modules.py)
records the signed word of each released box. With `00 c8` it records
`[-1, -1, 2, 1, 0, -2, -1]`. The two iteration temporaries come first.
The native output pointers retain their initial values.

An explicit `resource` requires a terminal operation. The
[lease example](../spec/examples/scoped-duty-matches.vive) calls
`settle` or `unwind` with each live handle.
[Owner return rules](../spec/SPEC.md#s-module-012) ·
[Nested arguments](owning-call-arguments.md) ·
[Earlier writer study](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/design/owning-module-contracts.md)
