# A commit whose outcome is unknown

A failed journal write can already be visible to another reader. This ordinary Vive package gives a caller a fresh transaction only after a refusal known to precede submission. Once an attempt may have changed external state, the caller gets either a receipt or an unresolved ticket for that attempt.

## Trace a lost acknowledgement

Install the [pinned Lean toolchain](../../../README.md#try-it). From `core/`, run `lake build vive nativeC` and run the journal client on Linux with Clang 18. The export grants host access to the module that declares the journal operations. The linker intercepts `fdatasync` so the test can return an error after a write has become visible.

```sh
study=design/protocol-obligations/commit-ticket
out=$(mktemp -d)
.lake/build/bin/nativeC export "$study/client.vive" drive vive_drive_commit \
  --trust-foreign-module "$study/attempt.vive" > "$out/drive.c" &&
clang-18 -O3 -std=c11 -pthread -Iruntime "$out/drive.c" "$study/journal.c" \
  -Wl,--wrap=fdatasync -o "$out/journal" &&
"$out/journal"
```

Compare the `lost-visible` and `lost-absent` lines. Both show `issues=1` and `receipt=1`. After three observations, `lost-visible` has `output=1 fresh=124`. After two, `lost-absent` has `output=0 fresh=0`. The result bit describes whether the write took effect. The `fresh` value comes from reopening the file. The `delegate-visible` line shows `receipt=0` even though the file contains the write. [Journal observer](journal.c) · [Resource and adapter rules](../../../std/resource.md) · [Related studies](../README.md)

## Choose the next operation

| Call | Success | Failure |
| --- | --- | --- |
| `prepare(Transaction)` | `Prepared` | The original `Transaction` |
| `submit(Prepared)` | A private `Receipt` | `CommitTicket` |
| `resolve(CommitTicket)` | Applied or unapplied `Receipt` | The original `CommitTicket` |
| `delegate(CommitTicket)` | Provider takes custody | Provider takes custody |

The caller may retry a refused preparation. Submission constructs the ticket before calling the writer. Resolution borrows the ticket, extracts its instance and request words, and observes the same attempt. It never calls the writer. The private receipt exposes its fields through `receipt_words`. The normal and error exits of delegation both consume the local authority without producing a receipt. [Library](attempt.vive) · [Client](client.vive)

The provider must ensure that preflight does not submit, that an acquisition names a valid instance and request, and that a resolved negative result excludes late application. Core checks the ownership of the declared types. The trusted provider establishes external identity and the meaning of its answers. The fixture's local delegation records that the provider acquired the obligation. It has no background recovery worker. In this fixture a process reopens an existing file to confirm what became visible. The experiment covers live processes on one filesystem.

## What Lean checks

The [original proof and full replay](https://github.com/vive-code-lang/vive/tree/9c9df99cffd56ee48ec46d7071beff317f06cd1c/core/design/protocol-obligations/commit-ticket) use the Core instruction graph at `9c9df99cff`. `CommitTicket.lean` recognizes the former `readRef` instruction. Use that revision and its build instructions for the repeated-refusal theorem and its mutation tests.

At that revision, the proof runs the Core parser and checker on the linked client and library. The first two submission instructions move the exact transaction into a ticket before the writer is reachable. No static procedure-call chain from `resolve` reaches `raw_write`.

For any finite sequence of refused observations, the driver offers the same site and request number each time. It returns to the retry instruction with its original ticket and an empty receipt slot. The proof follows the machine into `resolve`, through its loan and nine-instruction key helper, and back through both saved caller frames. It carries memory from each visit into the next. The interpreter stops at trusted foreign leaves, so the proof supplies the observer's refused status and permits arbitrary returned slots there. A resolver that submits again and one that swaps the two key words both pass ordinary type checking. The first fails the call-graph check and the second fails the check of the instructions selecting the observer's arguments. [Lean source at the study revision](https://github.com/vive-code-lang/vive/blob/9c9df99cffd56ee48ec46d7071beff317f06cd1c/core/design/protocol-obligations/commit-ticket/CommitTicket.lean)

The existing settlement model distinguishes a lost acknowledgement after zero or one application. Submitting again after the latter can apply twice. The static call result covers the checked program and the stated foreign leaf names. The provider's physical behavior and the complete native application are tested separately.

## Native experiment

The original study ran six journal cases under Clang 18 at `-O3` and GCC 13 with ASan/UBSan on both the generated C and the host. Seven misusing clients and two requests without the correct foreign-module grant are rejected. There are two concurrent callers for different sites with request number seven. Their writes rendezvous before returning the same uncertainty status. One writes a complete word and gets an injected `EIO` in place of the real `fdatasync`. The other leaves its file untouched. Later observations return independent receipts with opposite applied bits. A delegated ticket yields no receipt in either physical history. A fresh reader opens each file after the client has returned. [Host](journal.c) · [Full replay at the study revision](https://github.com/vive-code-lang/vive/blob/9c9df99cffd56ee48ec46d7071beff317f06cd1c/core/design/protocol-obligations/commit-ticket/replay.py)

The same caller can start a new `begin(site,serial)`. To admit a given key only once, this provider exclusively creates a claim file in its storage namespace. Freshly executed processes reoffer key seven during uncertainty, after a receipt, and after delegation. All three requests stop at admission. Key eight in the same namespace is admitted and then aborts before submission. A matched provider with exclusive creation removed runs the identical generated client against an existing claim, admits the duplicate, and writes a word where the original provider leaves zero. This scopes the identity guarantee to providers that implement it. The fixture does not synchronize the claim directory for crash recovery or establish distributed replay protection.

The observer prints actual provider counts and a per-invocation trace. `B/b` are admitted/refused begins, `P/p` admitted/refused preparations, `W/w` acknowledged/uncertain submissions, `O/o` definitive/unknown observations, `A` aborts and `D` delegations. Output 53 is the caller's unchanged sentinel on a failed export. Each process has its own output stream.

A separate native control gives keys `(1, 7)` and `(7, 1)` their own files with opposite outcomes. After one refused observation, the original driver reads the first file and returns its outcome. The altered but well-typed driver reads the second file and puts its outcome in a receipt still labeled `(1, 7)`. Both drivers submit once and observe twice. The replay exercises both possible outcomes with Clang and GCC. [Two-key host](transposed-key.c)

Giving the site and request number separate nominal types makes the ordinary checker reject three argument swaps. The matched release builds emitted identical instructions for the two library interfaces. [Nominal roles and native measurements](roles/README.md)

