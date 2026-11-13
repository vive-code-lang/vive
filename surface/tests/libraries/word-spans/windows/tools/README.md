Four post-implementation normal-tool histories freeze exactly15CLI calls:
check and eight APIs; original `read_window` context and provider-bound inspect;
a valid root body edit to `{ return Err(); }` followed by the unchanged API and
fresh context; then a stale old inspected-revision refusal without mutation.
The context keeps exact `view input:Words`, scalar parameters, domains and named
outcomes. The provider file stays byte-identical throughout the temporary run.

```sh
python3 surface/tests/libraries/word-spans/windows/tools/run.py \
  --lake /absolute/path/to/lake --output /tmp/vive-word-window-tools
```

`CASES.json` is the frozen policy and `../APIS.json` supplies independently frozen
API literals. The runner retains commands, raw streams and original/edited file
snapshots. Source context and provider-bound edit revisions have different
scopes; apply uses the inspected edit revision. AST/help checks do not execute
these histories. Root runs them after the feature commit.

There is no post-edit runtime, program build or whole-agent claim. Compiled
declaration queries may refresh/build the declaration host; report that activity
from the retained streams separately. Earlier Core/Reference/native cohorts and
null-empty actors remain separate evidence.
