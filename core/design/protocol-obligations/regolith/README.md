# A closed cursor can still hold its transaction

In the DefraDB storage team's writable Regolith experiment, commit refused while a cursor was open. It still refused after `cursor.close()` while the object was held. Closing and dropping the object before commit let the write persist. The Rust experiment covered nine direct outcomes across three arms.

## Trace close and release

Install the [pinned Lean toolchain](../../../README.md#try-it). From `core/`, run `lake build vive nativeC`. The [replay](check.py) compiles the checked client against a synchronous C provider with `cc -O2` by default. Its ten transactions are simulated by the [observer](observer.c). The database behavior above comes from the separate Rust experiment.

```sh
study=design/protocol-obligations/regolith
python3 "$study/check.py"
lake env lean "$study/HeldCursor.lean"
```

Expect `5 cursor misuses rejected` followed by `transactions=10 open=9 close=9 release=9 commit=3 abort=7 concurrent_owners=2`. Match each of the nine closes to a release. The two concurrent owners exercise the case where one transaction commits while the other is still held. Lean reports the axioms of `release_before_commit`. For the same API viewed from the caller, see the [Surface transition fixture](../../../../surface/tests/transitions/held-cursor/README.md). [Core resource rules](../../../std/resource.md) · [Other phase studies](../README.md)

## Which operation returns the transaction?

The Vive library transfers a `Transaction` into a `LiveCursor` on successful acquisition. Both outcomes of `close_cursor` transfer it into a `HeldCursor`. A failed close returns its cause as well. The holder still owns the transaction and cursor handle. Only `release_cursor` consumes the holder and recovers the original transaction. Its trusted adapter consumes the handle on each ordinary return. A provider that can refuse release while retaining the handle would need a different failure signature. [Library](cursor.vive)

| Operation | Success | Ordinary refusal |
| --- | --- | --- |
| Open cursor on transaction | Live cursor | Same transaction |
| Close I/O on live cursor | Held cursor | Held cursor and close cause |
| Release holder | Original transaction | Original transaction under this adapter's consuming convention |
| Commit transaction | Receipt | Same transaction |

The client reports the primary and close outcomes independently and rolls back if either failed. It tests a close failure with a zero-valued payload. A separate client procedure can commit one transaction while holding another transaction's cursor. An importing client cannot commit either cursor state, discard a holder, extract its private transaction, or use the transaction it already moved into an open cursor. There are no source-level lifetime parameters or runtime instance tags in the library. [Clients](client.vive)

Lean proves that every finite trace preserves the identity of the original transaction. Any trace from a closed holder to commit contains a release of that holder, including when unrelated work interleaves or the close returns an error. The trace model describes this library's protocol. It does not establish the behavior of an arbitrary foreign provider. [Proof](HeldCursor.lean)

The native observer models ten transactions. Nine acquire a cursor, each closes and releases exactly once. Three commit and seven abort. One transaction stays closed-but-held while another commits. The observer also tests open, release and commit refusal and preserves vacant result cells on failure. The [recorded comparison](https://github.com/vive-code-lang/vive/tree/c52965e7f12b08efe9d2b1efe85ec07f0c89838d/core/design/protocol-obligations/regolith) ran under Clang 18 and GCC 13 with ASan/UBSan. This fixture uses an instrumented synchronous C provider. The separate Regolith experiment supplies the database evidence. Neither run covered task cancellation during asynchronous close. [Native observer](observer.c)

