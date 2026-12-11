# Recovering linear task results

A child can finish before anyone takes its open file. Its scope still owns that file after the worker joins and even if the last observation disappears. In this Core library, beginning recovery transfers that obligation to an affine `FileRecovery`. A client can explicitly take each result or hand the recovery object to another procedure. The checker rejects forgetting it.

| Operation | Success | Refusal |
| --- | --- | --- |
| Poll an observation | Obtain a finished ticket rooted in the same scope | Keep the observation |
| Take a finished ticket | Receive one owned file | The job completed without a file |
| Poll recovery | The selected value owns both recovery and the child key | Keep recovery |
| Take the selection | Receive recovery and a file | Receive recovery alone |
| Finish recovery | Release the group | Keep recovery until every result has a disposition |

Beginning recovery consumes the scope before any provider operation can fail. A selection carries its own recovery owner, so there is no second recovery argument with which a caller could mix keys. A selected file may outlive the scope. Its `file_close` operation has a separate policy: the fixture can refuse before attempting the system close, in which case the caller retains a usable file. [Library](files.vive) · [Client](client.vive)

## What the checker and provider establish

Lean loads [client.vive](client.vive) with its imports and checks the instructions of three procedures from [files.vive](files.vive) against their reference-machine witnesses. It proves that starting recovery moves the exact handle without touching memory. After the host reply, selection either holds the owner and key together or restores the same owner. Taking a selection restores that owner on both exits and constructs one file only on the present exit, including when the file handle is zero. The five results depend on `propext`, `Classical.choice` and `Quot.sound`. The reference interpreter does not execute the trusted OS calls. [Proof](Source.lean)

Four assertion-enabled GCC 13.3 and Clang 18.1 builds at O3/LTO and ASan/UBSan each passed 54 native histories on public base `4ee179e8`. Across them, 480 real workers joined, 472 files were transferred and explicitly closed, and eight workers completed after an actual failed file acquisition. Fourteen paired source checks covered wrong roots, premature or repeated takes, implicit loss of an owner, private construction and vector failure custody. Native export refused all eight missing module grants. [Admission controls](admission.py) · [Pthread and file provider](provider.c)

The physical runs exercise the following cases.

- Dropping a ready ticket after the producing worker joined still prevents finishing recovery. The file keeps its kernel identity through transfer and remains readable after the scope finishes.
- A failed vector allocation before the first insert and a failed growth after the vector owns its first file both leave the source responsible for every file. The client also tries to release a nonempty `Vector<OpenFile>`.
- Retiring and reopening a group slot while a peer is live reuses its local child key. The file from the old group, the file from the new group and the peer's file retain distinct identities and return their own words.
- Closing standard input in an isolated host made `memfd_create` return descriptor 0. The trace shows the worker writing it, the caller reading it, and the eventual close followed by `EBADF`. Terminal absence uses a separate control-flow outcome. In a separate full trace, all 118 worker IDs matched successful thread creations and zero exits. Helgrind reported zero unsuppressed errors.

The same generated program was also linked with three dishonest providers. An early success left a live worker. Discarding an already joined child's file left a readable descriptor with no source owner. Using descriptor zero to mean absence leaked it even though both workers joined. The probe observed these states through the kernel, then recovered its own test resources. [Counterexamples](counterprovider.c)

The first version ran several OS calls inside C assertions. With `-DNDEBUG`, it recorded a join and a close while making zero calls to `pthread_join` and `pwrite`. Descriptor zero remained open and held an empty file. The corrected provider executes each OS effect before checking its outcome in every build. GCC and Clang each reran the 54 histories at O3/LTO with and without `NDEBUG`, and under ASan/UBSan with `NDEBUG`. When the first join refuses during observation, the caller returns failure, retains its output sentinel, and recovery joins both children and closes both files. A refused join in recovery itself retries and returns the original file. Injected `pwrite`, `fstat`, and `close` errors terminate the fixture before it records a false success. A refusal deliberately returned before `close` preserves the file. The fixture never retries an ambiguous system close.

## Representation and size

The scope, observation, finished ticket, recovery owner and file each occupy eight bytes on x86-64. A selection occupies sixteen, one word each for its owner and key. The ordinary vector descriptor occupies 24 bytes. Only the vector consumer imports the allocator. The table counts all function symbols in each separate `-Os -ffunction-sections -fno-asynchronous-unwind-tables` client object. It excludes the host provider, allocator and worker implementation.

| Entry | GCC bytes | Clang bytes |
| --- | ---: | ---: |
| Transfer two files through the vector | 1,544 | 1,091 |
| Observe and recover two terminal absences | 899 | 583 |
| Recover a file after a refused sibling spawn | 919 | 650 |
| Reuse a group while independent files remain live | 1,203 | 1,335 |
| Recover a joined but unclaimed file | 823 | 538 |

This fixture has one coordinator, two concurrent groups and up to two workers per group. It exercises one concrete result family with a trusted Linux provider. Source typing enforces responsibility after a granted transfer. Physical descriptor uniqueness, genuine joins, scheduler progress, cancellation, cross-thread transfer of the coordinator, throughput and a policy for arbitrary foreign resources require separate evidence.

## Reproduce

From `core/`, build the two named executables. The optional output directory preserves the exact generated units, source diagnostics and native rows. The counterprovider driver links those same units.

```sh
lake build vive nativeC
lake env lean bench/concurrency/linear-results/Source.lean
python3 bench/concurrency/linear-results/check.py --cc gcc-13 --ndebug --output /tmp/vive-linear-gcc
python3 bench/concurrency/linear-results/counterproviders.py --cc gcc-13 --ndebug /tmp/vive-linear-gcc
python3 bench/concurrency/linear-results/check.py --cc clang-18 --sanitize --ndebug
```
