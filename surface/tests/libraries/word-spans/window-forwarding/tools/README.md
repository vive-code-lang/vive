Five frozen normal tool histories compare nine window-alias APIs plus the
provider-free API, two authored dependency contexts, static editor E_ENTRY
refusals, one checked edit of the explicit read_one body and E_STALE refusal.
The independent expectations in CASES.json were authored from cb98cf706 Source
and manual APIs before this producer executed. Expected total: 21 CLI calls.
Only a dedicated /tmp copy changes. Target runtime and post-edit behavior are
separate gates.

Run from the repository root at the producer base:

```sh
python3 surface/tests/libraries/word-spans/window-forwarding/tools/run.py \
  --lake /absolute/path/to/pinned/lake \
  --output /tmp/vive-word-window-alias-tools-UNIQUE
```

The producer saves its exact script/plan/API literals, command argv/status/streams,
source/compiler/tool snapshots and events. A private transparent Lake shim records
actual declaration-host build requests and reproduces their streams and status.
It grants no program/native/Core baseline execution. The held declaration binary
and its before/after digest are private local witnesses; exclude the binary from
published source/evidence bundles. Preserve every failed attempt separately.

read_one context must retain first 1, last 3, index 0 and the actual public wrapper,
private helper chain and provider dependency. The provider-free context includes
the window wrapper and false-returning helper. Dependency context is transitive;
provider-bound inspect context contains the root and direct callee signatures.
Static aliases lack an authored brace block and must refuse inspect/apply with
E_ENTRY. The explicit counterpart must accept one checked physical body edit,
keep its exact API and all library/provider bytes, expose a fresh contracted
context and refuse the stale inspected revision with E_STALE.

Execution was unrun at the expectation freeze. No new numerical holdout, native theorem,
Core baseline, complete task cost or minimum 2x claim follows.

The first normal run at bd6f3e6c9 passed all five histories and 21 CLI calls
(process exit 0): 18 calls exited 0, two static editor calls exited 2/E_ENTRY,
and stale explicit apply exited 2/E_STALE. All ten API literals matched. Nineteen
actual `lake build declarations` requests exited 0, with identical held/before/
after declaration binary digests. No target runtime or native build occurred.
The inactive task-owned held binary was retired after checking its users; the
shared Core binary and cache remain. There was no failed attempt or expectation
correction in this tool qualification.
