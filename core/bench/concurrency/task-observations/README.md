# Scope-owned tasks and discardable observations

A task belongs to its scope even when nobody wants its result. This experiment implements that rule as an ordinary Vive library. The result is one discardable word. Two calls to `scope_open` mint independent scope owners, and each can issue a child numbered zero.

| Value | What its holder can do | Representation on x86-64 |
| --- | --- | ---: |
| `TaskScope` | Start children through a shared view, or consume the owner to begin closing | 8 bytes |
| `Observation@root` | Read one specific child's result, discard the observation, or move it into a collection belonging to that root | 8 bytes |
| `Observations@root` | Store observations for one root, pop them in reverse insertion order, or discard the whole collection | 24 bytes |
| `ClosingScope` | Retry finishing a partially closed group | 8 bytes |

The collection owns a standard `Vector<word>` of private child keys. Its single static anchor refers to the shared view of the actual scope owner. Inserting and popping transfer observations through that same view. The anchor occupies no C field. Clients cannot construct an observation from a number or read the group's private handle. A second view of the same owner also counts as a different anchor. The ordinary `Vector<Observation>` is rejected because it has nowhere to express an element's root. [Library](scope.vive) · [Client](client.vive)

A read that finds the child pending returns the observation to its caller. Closing consumes the open scope. It either finishes or returns a `ClosingScope`, which cannot spawn children. A close can join one child and then refuse. The provider retains its progress, and a later finish joins the remainder. A caller can move the closing scope to another procedure. The checker rejects implicitly dropping it or faulting with it still live.

## What was checked

Lean loads [client.vive](client.vive) with its imports, including the [scope](scope.vive) and its library dependencies. It checks the source types and both closing signatures. The proofs use the existing Core checker and reference interpreter. A live observation protects its view and its underlying owner. An admitted implicit disposal site cannot contain a type with no disposer. Dropping any finite sequence of other live slots preserves the scope's exact slot, including when dropping a collection changes allocator state. The four theorems use `propext` and `Quot.sound`. The disposal theorem `obligation_survives` also uses `Classical.choice`. [Proof](Source.lean)

On public parent `a3bb7b49`, the checker accepted 18 source controls and rejected their 18 mutations at the expected operations. Native export refused seven missing module grants. Four assertion-enabled GCC/Clang builds ran 52 histories each, creating and joining 580 workers in total. Two scopes held four live workers while observations from the first scope were discarded. Closing it left both workers of the other scope registered. Sixteen histories per build then exercised retirement and reuse: a fresh worker at the old physical slot and child key returned its new word, and the neighbor's original worker stayed live. The other histories cover refused opens, failed vector growth after a child started, a pending read, a refused third spawn, an empty close, and ordered result retrieval including zero and the maximum word. One separate syscall trace matched 145 created worker IDs to 145 zero exits. A Helgrind replay reported zero unsuppressed errors. [Source controls](admission.py) · [Pthread provider](host.c)

An early provider reused a closed slot with its old join cursor. A valid second open then failed on its first spawn. The provider now resets the slot after all its old children have joined. Keeping the original constructor reproduces the failure on the same checked client. Two more wrong implementations still type checked. Returning key zero on every pop failed the ordered-result check. Reporting successful close after joining only the first of two children failed the independent scope checkpoint. The provider must synchronize results and tell the truth about quiescence. This harness has one coordinating caller, up to two workers per scope, and a word result per worker. Sharing the provider between coordinators, transferring a scope to another thread, eventual progress, cancellation, and a terminal policy for linear results require separate work.

A second provider defect affected release builds. Earlier code put the physical join inside a C assertion. With `-DNDEBUG`, it marked a worker joined after making zero calls to `pthread_join`. The provider now saves the return from the join, checks it in every build, and advances the close cursor only on success. The corrected GCC and Clang runs each exercise O3/LTO with and without `NDEBUG`, plus ASan/UBSan with `NDEBUG`. In the extra two Linux probes, the first or second join returns a synthetic error. The owner keeps its current cursor, and a retry makes exactly two successful joins in three attempts before retiring the slot. [Join-refusal probe](join_refusal.c)

## Generated code

These are x86-64 machine-code bytes summed over all text symbols in each separately compiled object with `-Os -ffunction-sections -fno-asynchronous-unwind-tables`. The pthread provider and allocator are linked separately.

| Entry | GCC 13.3 | Clang 18.1 |
| --- | ---: | ---: |
| Two scopes, refusal and recovery | 903 | 424 |
| Store and read two results | 716 | 261 |
| Empty open and close | 101 | 62 |
| Retire, reopen, read both results | 673 | 373 |

The experiment measures layout and object size. It has no throughput or Rust/C++ comparison.

## Reproduce

From `core/`, with `vive` and `nativeC` built, run the following. The optional `--output DIRECTORY` retains emitted C, native rows and exact admission diagnostics.

```sh
lake env lean bench/concurrency/task-observations/Source.lean
python3 bench/concurrency/task-observations/check.py --cc gcc-13
python3 bench/concurrency/task-observations/check.py --cc gcc-13 --ndebug
python3 bench/concurrency/task-observations/check.py --cc clang-18 --sanitize --ndebug
```
