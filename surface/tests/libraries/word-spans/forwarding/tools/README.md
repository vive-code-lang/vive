Five frozen normal tool histories exercise all seven selected forwarding APIs,
authored alias context and no-block-editor refusals, plus one checked edit of an
explicit counterpart and stale-revision refusal. The expected total is 23 CLI
calls. Only a dedicated /tmp copy changes. This is separate from runtime,
post-edit behavior and complete task costs.

Run from the repository root:

```sh
python3 surface/tests/libraries/word-spans/forwarding/tools/run.py \
  --lake /absolute/path/to/pinned/lake --output /tmp/vive-word-forwarding-tools-UNIQUE
```

The producer saves its exact script/plan/API literals, CLI argv/status/streams,
source/compiler/tool snapshots and event summaries. A private transparent Lake
shim records actual declaration-host build requests and streams; it does not
change the commands or select program/native/Core baseline runs. Normal compiled
queries may refresh the `declarations` host. Its before/after digest and build
scope are reported separately. Keep first failed attempts and expectation
corrections alongside later successful receipts.

`--dependencies` context expands selected bodies transitively. Provider-bound
`edit inspect --context` contains the root and direct callee signatures. Static
forwarding declarations have no authored brace block: inspect/apply must return
E_ENTRY. The explicit counterpart uses its own inspected provider-bound revision;
an older revision must refuse another apply with E_STALE.

The first normal run at c0c5e5dc3 passed all five histories and 23 CLI calls:
20 exited 0, two static editor refusals exited 2/E_ENTRY, and the stale explicit
apply exited 2/E_STALE. All seven API literals matched. Nineteen recorded
`lake build declarations` requests exited 0; the declaration binary digest stayed
the same. No program/native/Core baseline execution occurred, and no expectation
correction was needed. Saved receipts retain the producer, plan, complete command
streams, original/edited files, tool sources and host-build observations.
