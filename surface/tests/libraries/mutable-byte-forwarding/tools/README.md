The four post-implementation normal-tool histories freeze a check, seven exact
canonical APIs, and the `seeded` dependency context with its authored declaration,
`a=5` binding, caller `edit` and helper `view`. Static `edit inspect` and
`edit apply` both require `E_ENTRY` without mutation; apply uses the original
context revision. The runner then physically replaces only the imported `whole`
body with `Err(0)` and requires a fresh dependency revision, changed body and
unchanged `seeded` API. The selected dependency closure contracts after that edit.

All 13 CLI calls operate on temporary copies preserving the actual provider's
`../mutable-bytes/provider.vive` import. The client and both provider files remain
byte-identical. `CASES.json` is the frozen policy; raw command streams and original
and changed snapshots are retained in the chosen output directory.

```sh
python3 surface/tests/libraries/mutable-byte-forwarding/tools/run.py \
  --lake /absolute/path/to/lake --output /tmp/vive-mutable-forwarding-tools
```

AST/help checks validate only the runner, not these histories. The integration
owner executes qualification after the feature commit and declaration-host
refresh. Compiled queries may build that host; no zero-Core-build claim follows.
There is no Reference/native program execution, post-edit runtime or whole-agent
cost claim. Earlier reused behavior histories remain a separate cohort.
