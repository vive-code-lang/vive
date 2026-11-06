# Task-owned receipt storage

`surface/tools/focused_store.py` implements the disk adapter for the frozen
[focused wire contract](WIRE.md). It is internal tooling, with no new public
command, Source grammar, compiler default or edit authority. Its first independent
component qualification is pending at introduction; the tests use the previously
frozen four W/R/F triples and filesystem failures, not generated compiler outputs.

The qualified filesystem profile is Linux. Other platforms may import this
module, but FileStore admission refuses before creating a directory or using
Linux flags. Linux filesystem controls are explicitly scoped to Linux; a separate
unsupported-platform control checks the early refusal. This is not a macOS or
Windows filesystem qualification.

Use `FileStore(new_path, create=True)` to initialize a new owned directory, and
`FileStore(path)` to reopen one. Both support `with`/`close()`, the same staged
transaction interface as `focused_delivery.MemoryStore`, and committed exact-byte
lookup. Explicit reopen limits must match the stored limits. An existing empty
or unknown directory is never initialized implicitly.

The canonical LF-terminated ASCII JSON `snapshot.json` contains configured limits,
exact object/decoded-byte totals and sorted per-kind arrays of digest, byte count
and canonical base64. A catalog has at most 128 committed objects and 1 MiB decoded
bytes; smaller limits are allowed. There is no eviction. Catalog framing and
metadata have a separate computed ceiling below 1.5 MiB. Transactions stage one
wire and one receipt privately; both staged readbacks are required before commit.
Committed payloads retain their exact bytes. A successful commit invalidates older
outstanding transactions; this is a single-process writer, without locking or
multiwriter transactions.

The directory must be canonical, owned and mode 0700. Files must be owned, regular,
single-link and mode 0600. Pinned descriptors, no-follow/nonblocking opens and
opened-object checks reject substituted paths, symlinks and FIFOs. Operations
recheck the previous catalog's bytes and inode. Extra entries, including crash
staging files, refuse rather than trigger speculative recovery or deletion of
unknown data. Only the failing attempt's own identified temporary may be cleaned.

Publication proceeds by writing an exclusive temporary, syncing it, reading back
its exact bytes, rechecking the old snapshot, and atomically replacing the catalog.
Failures before replacement preserve the prior committed snapshot and memory.
The fault tests inject write/replace errors **before** their filesystem action;
they establish no universal rollback guarantee for every filesystem failure mode.

Once replacement succeeds, publication has happened. A later directory-fsync
`OSError` leaves publication successful and reports
`durability_status="published-durability-unconfirmed"`,
`durability_confirmed=False` and an explicit `durability_error`. Successful relevant
file/directory sync calls report `published-fsync-confirmed-on-this-host`/True.
Creation also syncs the containing parent after mkdir. Reopen validates the bytes
but performs no fresh sync and reports `reopened-no-fsync-confirmation`/False.
These host fields are outside frozen wire records; none is a universal power-loss
guarantee, hard filesystem deadline or malicious-owner sandbox.

Reopen rejects wrong shapes/types, duplicate keys, floats, Bool counts/limits,
bad digests/base64/lengths/order, exceeded limits and noncanonical physical JSON.
External byte-identical catalog replacement invalidates an already open instance;
reopening a valid replacement is allowed. Catalogs are not signed history.
Known references still validate exact payloads or fail lookup.

The adapter deliberately reuses the reviewed pure module's private transaction
and map interface. Changes to that dependency need deliberate review. Ordinary
Python imports authenticate no loaded source. The separate pure presenter approval
does not approve this adapter or qualify an actual sealed-worker receiver. These
tests establish no provider freshness, client Core admission, runtime behavior,
minimum 2× whole-agent savings or native correctness theorem.

```sh
.venv/bin/python -B -m unittest surface.tests.component.test_focused_store
.venv/bin/python -O -B -m unittest surface.tests.component.test_focused_store
```

The FIFO check runs in a timeout-guarded child: a hang is a failed test. Failed
attempts and exact qualification revisions belong in the retained evidence;
later summaries must distinguish these component tests from real-worker delivery.
