# A callback fault with live sibling views

A caller holds a shared view of the left half of a buffer while a
[callback](callback.vive) edits an owned element in the right half. On
ordinary refusal, the caller can still read through the left view. On a
modeled fault, execution unwinds through the caller and releases its owners.
The exported C function returns `false` in both cases. Its trace shows which
path ran.

## Run both clients

Use the [Core toolchain](../../README.md#try-it) and Clang on Linux. From
`core/`, export the [sibling client](siblings.vive) and the
[separate-buffer client](distinct.vive) against the same [C harness](audit.c).
Each executable runs all three callback modes and exits 0 if the checks pass.

```sh
case_dir=examples/sibling-fault-receiver
out=$(mktemp -d)
for client in siblings distinct; do
  lake exe nativeC export "$case_dir/$client.vive" run vive_receiver > "$out/$client.c"
  clang -std=c11 -O1 -g \
    -Iruntime "-DGENERATED=\"$out/$client.c\"" "$case_dir/audit.c" -o "$out/$client"
  "$out/$client"
done
```

Read the `end mode=` lines. The four trace bytes record the callback's
edit, the caller's read of the left payload, the wrapper's ordinary outcome
and the outer caller's continuation.

| Mode | Result | Trace | What ran |
| --- | --- | --- | --- |
| 0, success | `ok=1 answer=911` | `171,9,1,201` | The callback edited the right payload. The caller read 9 from the left and published the answer. |
| 1, ordinary refusal | `ok=0 answer=1234567` | `171,9,2,202` | The caller read 9 and took its refusal edge. The answer still holds the host's initial value. |
| 2, modeled fault | `ok=0 answer=1234567` | `171,0,0,0` | The edit completed. Unwinding skipped both ordinary continuations and ran the host release callbacks. |

The harness records five allocations and five releases per mode for the
sibling client. The separate-buffer client holds two backing allocations,
so it records six of each. Read the `free` lines in sibling mode 2 to
follow destruction of the four payloads and then their shared backing.

To see the admission boundary, run
`lake exe vive check examples/sibling-fault-receiver/overlap.vive`.
Expect exit 1 with a live-read-span diagnostic. This
[client](overlap.vive) takes a shared view of the same child it tries to
edit. The [joined-worker example](../joined-sibling-fault-receiver/README.md)
holds a disjoint view while the parent waits for two workers.

## Recorded qualification

The [original report](RESULT.md) used the frozen client sources with
compiler `f5551dfd306629c3c6decf6c91daa1833be03f9c` and GCC 13.3
with AddressSanitizer and UndefinedBehaviorSanitizer. It records three
modes for each accepted client and rejection of true overlap during both
checking and export. At the earlier baseline `8cb65a78`, both the sibling
and overlap clients failed checking. [Recorded commands](evidence/commands.json) · [Sibling release trace](evidence/siblings.native.stdout) · [Separate-buffer trace](evidence/distinct.native.stdout)

These observations cover synchronous calls and the three selected outcomes.
A protocol that requires settlement on every exit needs explicit
[resource rules](../../std/resource.md). The host's release callback frees
storage during unwinding. Settlement requires an operation of its own.
