# Pass an owning result to a consuming helper

Arguments evaluate from left to right. The caller holds the result of
an earlier argument while it evaluates the next one. The outer call
takes its arguments after evaluation succeeds.

In [`throughPair`](../tests/modules/composition/entry.vive), two boxes
move into the result of `b.packed`. The next argument adds 1 to a
value with upper bound 127.

```vive
return b.finishPair(b.packed(move first, move second, n)?, n + 1)?
```

| Input | Who releases the boxes? |
| --- | --- |
| 12 | `finishPair` opens the pair and transfers both boxes to `finish`. The call returns 12. |
| 127 | The addition refuses. The caller disposes the pair before returning. `finishPair` never starts. |

`throughBatch` puts both boxes inside two records and an alternative.
On refusal, disposal follows the active alternative and releases the
record fields in reverse order. In both examples the [native test](../tests/component/test_composable_modules.py)
observes −2 followed by −1 and checks that a refusal leaves the
output pointer untouched.

If a temporary contains a resource without an implicit disposer,
bind it by name and handle refusal with its terminal operation before
transferring it. Follow the [lease example](../spec/examples/scoped-duty-matches.vive)
for explicit cleanup.

[Library and disposer](owning-module-contracts.md) ·
[Argument evaluation rules](../spec/SPEC.md#s-module-021) ·
[Earlier writer traces](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/design/owning-call-arguments.md)
