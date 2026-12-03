# Retained parent view across joined workers

The [parent](joined.vive) keeps a shared view of its left buffer range
while two workers receive independent words. After both return, the parent
adds their results, reads 9 through the view and runs the
[sibling callback](../sibling-fault-receiver/README.md). A fourth run
forces the thread launch to fail and exercises the parent's `unstarted` edge.

## Run the four cases

From `core/`, use the [Core toolchain](../../README.md#try-it), Clang on
Linux, pthreads and a linker supporting `--wrap`. The [C harness](audit.c)
wraps `pthread_create` and `pthread_join` to count starts and joins and to
inject `EAGAIN` on the last call to `pthread_create`.

```sh
case_dir=examples/joined-sibling-fault-receiver
out=$(mktemp -d)
lake exe nativeC export "$case_dir/joined.vive" run vive_receiver > "$out/joined.c"
clang -std=c11 -O1 -g -pthread \
  -Iruntime "-DGENERATED=\"$out/joined.c\"" "$case_dir/audit.c" \
  -Wl,--wrap=pthread_create -Wl,--wrap=pthread_join -o "$out/joined"
"$out/joined"
```

Look for four `end case=` lines, each with `allocations=5 releases=5`.
A successful launch uses the new thread for the left worker and the calling
thread for the right worker, then joins once. The last four trace bytes
record the workers' sum, a refusal marker, the original inputs' sum on
launch refusal and the parent's read after a successful join.

| Case | What the parent observes | Native result | Real starts / joins |
| --- | --- | --- | --- |
| 0, callback success | Worker results sum to 21. The parent reads 9, runs the callback and publishes 911. | `ok=1 answer=911` | 1 / 1 |
| 1, ordinary refusal | After the same join and read, the callback returns through its refusal edge. | `ok=0 answer=1234567` | 1 / 1 |
| 2, modeled fault | The join and read finish before the callback faults. The caller's owning slots are released during unwinding. | `ok=0 answer=1234567` | 1 / 1 |
| 3, launch refused | The `unstarted` edge receives the original inputs, whose sum is 18. It skips the callback. | `ok=0 answer=1234567` | 0 / 0 |

The host initializes the answer to 1234567. Only success writes an answer.
The harness checks the trace and release counts and exits 0 when all four
cases match.

## Check who holds the view

Run `lake exe vive check examples/joined-sibling-fault-receiver/transfer-view.vive`.
Expect exit 1 at the parallel call. This [client](transfer-view.vive)
passes the parent's `slice<owner>` to a worker, where the element type
fails the sharing rule. In the accepted client the view stays in the parent
throughout the join. [Joined worker rules](../../spec/SPEC.md#joined-workers-in-typed-storage)

## Recorded qualification

The [original four-case report](RESULT.md) and [source audit](SOURCE.md)
refer to compiler `58ab612edab4dd565dcfb68b76440b0e1a567689`. The run
used that revision's tools, standard library and runtime with GCC 13.3,
AddressSanitizer and UndefinedBehaviorSanitizer. It exercised the typed
scalar export with the parent holding both owned ranges. The source audit
follows the launch, join and fault paths at that revision.

The original packet `joined-receiver.tgz` at Vive B44156 contains the
generated C, commands, exit codes, raw output, diagnostics and source
freeze records. Paths under `outputs/` in the report refer to that packet.
The recipe above runs the four checked-in sources with a local compiler.
