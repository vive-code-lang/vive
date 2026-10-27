# A commit whose outcome is unknown

A failed journal write can already be visible to another reader. This ordinary Vive package gives a caller a fresh transaction only after a refusal known to precede submission. Once an attempt may have changed external state, the caller gets either a receipt or an unresolved ticket for that attempt.

| Call | Success | Failure |
| --- | --- | --- |
| `prepare(Transaction)` | `Prepared` | The original `Transaction` |
| `submit(Prepared)` | A private `Receipt` | `CommitTicket` |
| `resolve(CommitTicket)` | Applied or unapplied `Receipt` | The original `CommitTicket` |
| `delegate(CommitTicket)` | Provider takes custody | Provider takes custody |

The caller may retry a refused preparation. Submission constructs the ticket before calling the writer. Resolution borrows the ticket, extracts its instance and request words, and observes the same attempt. It never calls the writer. The private receipt exposes its fields through `receipt_words`. The normal and error exits of delegation both consume the local authority without producing a receipt. [Library](attempt.vive) · [Client](client.vive)

The provider must ensure that preflight does not submit, that an acquisition names a valid instance and request, and that a resolved negative result excludes late application. Core checks the ownership of the declared types. The trusted provider establishes external identity and the meaning of its answers. In this fixture a process reopens an existing file to confirm what became visible. There is no crash, production database or power-loss durability inference.

## Native experiment

The six cases run with optimized Clang 18 and GCC 13 with the generated C and host under ASan/UBSan. Seven misusing clients and two requests without the correct foreign-module grant are rejected. There are two concurrent callers for different sites with request number seven. Their writes rendezvous before returning the same uncertainty status. One writes a complete word and gets an injected `EIO` at `fdatasync`. The other leaves its file untouched. Later observations return independent receipts with opposite applied bits. A delegated ticket yields no receipt in either physical history. Each fresh process independently opens its file after the client has returned. [Host](journal.c) · [Replay](replay.py)

Run from a checkout with the pinned Core tools built.

```sh
python3 core/design/protocol-obligations/commit-ticket/replay.py --core core
```
