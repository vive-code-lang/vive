# Owned channels on the typed Core target

The ordinary Core checker now checks a structured pair of named procedures. A library supplies the capacity-one queue. A second library describes the permitted sequence of messages and their element layouts. The same `nativeC export` command generates each client and its two worker bodies. The caller supplies the trusted queue implementation and links pthreads. [Channel library](../../../std/owned_channel.vive) · [Session library](../../../std/buffer_session.vive) · [Native provider](../../../runtime/owned_channel.c)

```vive
parallel write_session tx first second | read_session rx x y -> both failed received failed unstarted
```

The five labels correspond to both workers succeeding, only the left succeeding, only the right succeeding, both refusing, and dispatch refusing before either starts. Labels can coincide when the ordinary ownership checker can join their incoming states. Each worker has separate slots. Native code starts the left worker on a joinable pthread and executes the right on the current thread. The parent selects its continuation after joining the child. [Mixed custody client](outcomes.vive) · [Nested launch](nested.vive)

Words, floating values, owned memory, and containers of mobile elements can cross the boundary. Public records derive mobility from their fields. A sealed resource or private record requires the declaring module’s `mobile` marker and mobile fields. Both joined workers can read the same incoming `bytes` argument, including several reads in one worker. Distinct mutable windows must be disjoint before dispatch. A borrowed byte view cannot be sent on a channel. [Parallel fill](../joined-bytes/fill.vive) A worker with a reachable `fault` or an external C call lacking the `threadsafe` promise is refused. Trusted providers must synchronize shared state, return normally, preserve the surrounding cancellation policy and implement their declared custody. A table initializer cannot reach runtime dispatch. [Admission cases](admission.py)

`SessionNext<Header,word,SessionNext<Body,word,SessionEnd>>` fixes the send and receive order. The endpoint and message are mandatory resources. A full queue returns the message and the prior sender phase. Finishing normally requires `SessionEnd`. Explicit receiver abort refuses while a message is resident and returns the previous phase. The provider stores the original word-buffer descriptor until receive. [Two-message client](session.vive)

## Native cancellation and formal scope

At `9797634f`, canceling the parent at `pthread_join` left one original allocation live and the child unjoined. Canceling the child at its semaphore wait let the parent publish `713` while the allocation remained live. The parent counterexample stops its subprocess before the abandoned child can touch the expired stack.

At `73bde444`, a checked scalar/view entry disables pthread cancellation through internal cleanup, join, and output publication. Each new child independently disables cancellation before its callback. The wrapper restores the caller’s previous state. The owning host exporter refuses a reachable parallel operation because a host-owned output needs a separate cancellation handoff. Under Clang 18 and fatal ASan/UBSan, both cancellation cases and an already-disabled caller joined the child, released the original buffer once and published `713`. [Reproducer](cancel.py) · [Linux pthread join semantics](https://man7.org/linux/man-pages/man3/pthread_join.3.html)

Lean proves that the actual reference-machine writebacks for disjoint worker slots commute for arbitrary returned frames, and that refused dispatch leaves the entire frame and memory unchanged. A separate queue model conserves the occurrence count of each message across every modeled history and forbids receiver close with a resident message. The reference executes checked workers on a left-then-right schedule. Real native synchronization and foreign behavior are exercised separately. General progress, arbitrary pthread schedules, and the C provider’s refinement to the queue model remain open. [Frame proof](Custody.lean) · [Queue proof](Queue.lean) · [Scheduled reference cases](Reference.lean)

Two locally valid sessions can still deadlock when one worker sends on its outgoing queue before servicing its incoming queue. The finite network model can check the order of those operations once for every payload of the declared types. [Finite network effects](../network-effects/README.md)

## Checking scalar spawn and await

One explicit Core `parallel` admits a foreground continuation and one child. Either
both start or neither starts. A successful native dispatch runs the right arm on a
pthread and the left arm on the caller. The four worker outcomes become observable
after the join. To lower two fallible spawns, put the next dispatch in the first
foreground continuation. If the second dispatch fails, the first child still runs
and its result reaches the outer join. A frontend must discharge that child before
leaving its scope. The fixture also covers a group with no inputs or outputs in
either worker. [Scalar groups](scalar-spawn.vive)

The regular native study checks the number of successful starts and joins and
injects a failing `pthread_join` in a separate process. The generated caller aborts
on that host failure. A worker's ordinary refusal selects a joined continuation. On Linux, add `--kernel-refusal` to the native command below to make
the kernel refuse a real launch with `EAGAIN`. Only a short-lived probe lowers its
own soft thread limit, switching to `nobody` if invoked as root. The serial
reference checks the same published scalar values with independent admission
decisions at the two dispatches. The fixture exercises scoped joins. General task
handles and cancellation belong to separate interfaces. [Native harness](host.c) · [Reference](Reference.lean)

The [Linux library evidence](../../../../docs/artifacts/inventories/scoped-scalar-elf-linux.json)
records 16 single/group builds with Clang 18 and GCC 13 against glibc 2.31 and
2.39. On 2.31 only the concurrent exports need the separate libpthread. The saved
reader also checks 48 generated-header calls and 21 native dispatch observations.
The Surface client in this study invokes the checked Core provider directly.
Run the following from the repository root.

```sh
python3 scripts/artifacts.py restore scoped-scalar-elf-linux --from release
python3 .research-cache/evidence/pattern-in-scope/scoped-scalar-elf-linux-20261115/review_saved.py
```

## Measurements

The session source is `6a02edfb` over protected compiler `73bde444`. Both descend from `ecc84913`. The default Lean build completed 511 targets. Its audit covered 7,079 public theorems, and the six focused frame/queue theorems were checked separately. Optimized Clang and fatal ASan/UBSan each passed 114 checked calls, plus two independently occupied channels with four original FIFO backing addresses. The suite includes all four worker exit combinations, unstarted dispatch, nested launch refusal, allocation refusal, and a full-queue session retry. Six positive controls and thirteen rejected programs cover the type boundary. Thirty-six reference cases cover ordinary custody, allocation refusal, and independently selected nested dispatch refusal. Three Core exports retained literal C, and two joined roots linked and executed in one embedded C unit.

Replacing the session library with phase-erasing aliases makes premature finish type-correct. The same client, queue provider, native policy and executable harness then measure the code cost of the nominal wrappers. Both stripped executable files occupied 14,632 bytes on this x86-64 Linux host.

| Clang 18 | Typed object `.text` | Erased object `.text` | Typed executable `.text` | Erased executable `.text` |
| --- | ---: | ---: | ---: | ---: |
| `-O3` | 973 B | 845 B | 1,936 B | 1,808 B |
| `-Oz` | 1,382 B | 1,256 B | 2,229 B | 2,103 B |

At `-O3`, the root occupied 490 bytes in both objects. The producer occupied 483 bytes with typed phases and 355 bytes with erased aliases. In two generated send wrappers, passing the message field directly to the checked call removed all 128 excess bytes. Projecting only the sender field removed zero. At `-Oz`, projecting both fields removed 95 bytes and left 31 bytes over the erased object. All four generated-C variants passed the same 114 native cases. These interventions locate a compiler opportunity. Elapsed performance and cross-language binary comparisons are separate measurements. [Raw size rows](results/footprint.tsv) · [Field interventions](results/field-projections.tsv) · [Control library](erased_session.vive)

For the erased measurement, the script drops the type arguments on `SessionSender`, `SessionReceiver` and `SessionMessage` in a copy of the client. Those three plain aliases name the queue endpoints and the word buffer. Both clients retain the same explicit type arguments on every call.

Run the current clients from `core/` with `vive` and `nativeC` built in `.lake/build/bin`. Set `CLANG` to a C compiler with its address and undefined-behavior sanitizer runtimes.

```sh
P=bench/concurrency/owned-channel
python3 "$P/check.py" /tmp/vive-channel/native --clang "$CLANG"
python3 "$P/admission.py" /tmp/vive-channel/admission
python3 "$P/cancel.py" /tmp/vive-channel/protected protected --clang "$CLANG"
lake env lean "$P/Custody.lean"
lake env lean "$P/Queue.lean"
lake env lean --run "$P/Reference.lean" "$P/outcomes.vive" "$P/nested.vive"
python3 "$P/footprint.py" /tmp/vive-channel/size --cohort /tmp/vive-channel/native --clang "$CLANG"
```

The table above records the original word-session compiler experiment. Its [boundary comparison](boundaries.py) feeds identical draft clients to the candidate and `ecc84913`. The [field projection experiment](projection.py) edits specific instructions in that candidate’s generated C. Reproduce those two measurements with the original clients, compiler revisions and generated units listed above. The current implementation has a separate [word-size comparison and mixed-layout client](../typed-wire/README.md). The generic channel now transfers buffers of mobile elements, including mandatory resources. Separate clients move real pipes, Unix sockets and Rust-backed cursors. A thread-affine or borrowed payload is rejected. The original `System` profile still runs its historical programs. [Generic transfer and native witnesses](../mobile-buffer/README.md)
