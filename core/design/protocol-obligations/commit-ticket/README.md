# A commit whose outcome is unknown

A failed journal write can already be visible to another reader. This ordinary Vive package gives a caller a fresh transaction only after a refusal known to precede submission. Once an attempt may have changed external state, the caller gets either a receipt or an unresolved ticket for that attempt.

| Call | Success | Failure |
| --- | --- | --- |
| `prepare(Transaction)` | `Prepared` | The original `Transaction` |
| `submit(Prepared)` | A private `Receipt` | `CommitTicket` |
| `resolve(CommitTicket)` | Applied or unapplied `Receipt` | The original `CommitTicket` |
| `delegate(CommitTicket)` | Provider takes custody | Provider takes custody |

The caller may retry a refused preparation. Submission constructs the ticket before calling the writer. Resolution borrows the ticket, extracts its instance and request words, and observes the same attempt. It never calls the writer. The private receipt exposes its fields through `receipt_words`. The normal and error exits of delegation both consume the local authority without producing a receipt. [Library](attempt.vive) · [Client](client.vive)

The provider must ensure that preflight does not submit, that an acquisition names a valid instance and request, and that a resolved negative result excludes late application. Core checks the ownership of the declared types. The trusted provider establishes external identity and the meaning of its answers. The fixture's local delegation records that the provider acquired the obligation. It has no background recovery worker. In this fixture a process reopens an existing file to confirm what became visible. The experiment covers live processes on one filesystem.

## What Lean checks

The proof runs the real parser and checker on the linked client and library. It checks that the first two submission instructions move the exact transaction into a ticket before the writer is reachable. The nine-instruction key helper returns the original view and its two words in order, for arbitrary 64-bit values. No static procedure-call chain from `resolve` reaches `raw_write`. The concrete driver enters resolution at its retry site. When the observer refuses, its staged slots may contain any values, and the real return restores that same driver frame with the ticket and no receipt. An intentionally resubmitting resolver still passes the ordinary type checker, but its call chain fails the proof. [Lean source](CommitTicket.lean)

The existing settlement model distinguishes a lost acknowledgement after zero or one application. Submitting again after the latter can apply twice. The static call result covers the checked program and the stated foreign leaf names. The provider's physical behavior and the complete native application are tested separately.

## Native experiment

The six cases run with optimized Clang 18 and GCC 13 with the generated C and host under ASan/UBSan. Seven misusing clients and two requests without the correct foreign-module grant are rejected. There are two concurrent callers for different sites with request number seven. Their writes rendezvous before returning the same uncertainty status. One writes a complete word and gets an injected `EIO` in place of the real `fdatasync`. The other leaves its file untouched. Later observations return independent receipts with opposite applied bits. A delegated ticket yields no receipt in either physical history. A fresh reader opens each file after the client has returned. [Host](journal.c) · [Replay](replay.py)

The same caller can start a new `begin(site,serial)`. To admit a given key only once, this provider exclusively creates a claim file in its storage namespace. Freshly executed processes reoffer key seven during uncertainty, after a receipt, and after delegation. All three requests stop at admission. Key eight in the same namespace is admitted and then aborts before submission. A matched provider with exclusive creation removed runs the identical generated client against an existing claim, admits the duplicate, and writes a word where the original provider leaves zero. This scopes the identity guarantee to providers that implement it. The fixture does not synchronize the claim directory for crash recovery or establish distributed replay protection.

The observer prints actual provider counts and a per-invocation trace. `B/b` are admitted/refused begins, `P/p` admitted/refused preparations, `W/w` acknowledged/uncertain submissions, `O/o` definitive/unknown observations, `A` aborts and `D` delegations. Output 53 is the caller's unchanged sentinel on a failed export. Each process has its own output stream.

Run from a checkout with the pinned Core tools built.

```sh
python3 core/design/protocol-obligations/commit-ticket/replay.py --core core --lean "$(command -v lean)"
```
