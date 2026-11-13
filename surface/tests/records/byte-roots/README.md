# A header stays a value

Copyable records now compose with explicit Bytes roots in one standalone normal
Source module. Capture a header, mutate its backing bytes later, and retain the
captured field values. Record-parameter assignment changes the helper's snapshot;
nested scalar/Bool records and Source-only record outcomes keep their existing
contracts. Records contain scalar values, never a stored byte descriptor or loan.

The [Source](source.vive), [24 manual histories](CASES.json) and
[contract](CONTRACT.md) were frozen at `5a5bf724a` before admission changed.
The actual old frontend rejects the combination with S_VIEW. The implementation
opens only standalone all-Source bodies. Core prototypes/targets, forwarding,
operations, resources, host/Words mixtures and mutable record module imports
remain excluded. Existing field/type closure, cycle/layout and slot budgets
remain. Source-valued record APIs still refuse native export with S_ENTRY.

The first actual runtime exits 0/report passes: **133 commands**, comprising
131 successful commands and two intentional Source-only native refusals.
**48 Reference / 96 native observations** cover both normal Source export modes
and GCC O0/O3. Eight scalar entries use unchanged native signatures; sixteen
normal products receive actual Core admission. Independent C consumers check
all bytes, canaries and output sentinels. Snapshots survive later writes and
callee parameter replacement; nested Bool/narrow guards, relative windows,
count-prefix traps and ordinary record-valued Err(0) retain their distinctions.
These cases do not independently prove constructor first-failing-field order.

All **32 owned executables** retired: **502,496 logical / 524,288 allocated
bytes**. No Rust outputs. Producing base `5a5bf724a` plus captured compiler/test
files and prebuilt Core identities is not a clean-commit or fresh-Core run.
Paired D152/C163 reviews existing word slots and byte frames; no Core source,
operation, ABI, mandatory runtime or reviewed-lock change.

**61 focused methods pass normal/-O; 81 units pass.** Original Source failures
remain separate: the complete raw-profile fixture first hit unsupported syntax;
a minimal raw actor now reaches the intended S_VIEW. The historical standalone
unused-record actor is intentionally adopted under this extension. A stale
import-only assertion was already invalid before the record change, verified
against exact baseline `5a5bf724a`; it is adopted under earlier S-MODULE-010.
[Explicit adoptions](ADOPTION.json) preserve both complete original actor files
and codes; the historical CASES.json is unchanged. No new #396 module grant or
additional runtime history follows from that old import actor.

```sh
python3 surface/tests/records/byte-roots/runtime.py /tmp/vive-record-bytes \
  --head "$(git rev-parse HEAD)"
```

Use unused output and stable HEAD/compiler/fixtures/tools. Raw runtime:
`/tmp/vive-byte-records-runtime-396-1113`; Source/spec/baseline receipts use
`/tmp/vive-byte-records-396-*`. Immutable release retention is pending.
Public editing, broader record/borrow/resource composition, native refinement,
performance/deployment and whole-agent token gates remain separate. A value
snapshot does not add rollback, object identity or automatic finalization.
