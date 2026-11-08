# Checked body edits

An agent can replace one scalar function body against an exact source revision. The experimental tool checks the complete updated module graph before publishing the entry file. A stale revision, malformed body or semantic error leaves the source unchanged.

```sh
python3 surface/tools/edit.py inspect path/to/module.vive --entry solve
python3 surface/tools/edit.py apply path/to/module.vive --entry solve \
  --expect REVISION_FROM_INSPECT --body-file /tmp/body.txt
```

`body.txt` contains one complete brace-delimited body, for example `{ return n + 2; }`. It cannot append another declaration. The entry may be public or private. Existing signatures, other declarations, comments outside the body and file permissions are preserved. A parseable module with a semantic error may be inspected and repaired; an unrelated unresolved error still prevents publication.

## What a successful edit means

`validation: surface-check-passed` means the complete resulting module passed the current Surface checker. `core_admission: not-run` is explicit: the editor does not emit Core, build a native binary or establish that the program meets the user's intent. Run independent behavior tests before accepting the change.

For a single file, the revision is Git's normal blob identity for the exact file bytes. For the bounded pure-module profile, it identifies a domain-separated, canonical manifest of every loaded relative path and exact source text, including private bodies and unused imports. These replies add `revision_scope: complete-module-source-graph`. Computing the identity neither creates a commit nor adds an object to Git. Compiler versions, external Core libraries, tests and user intent remain outside this source revision.

A dependency's private body can change execution without changing its public API fingerprint. Such a change invalidates an old edit revision. The writer checks the captured dependencies again before replacing the entry file. It never edits an imported body through the entry file: selecting `units.step` for an entry-file edit rejects with `E_ENTRY`. Open the owning source as an entry for a separate edit when its imports resolve under that entry's root.

`inspect` returns the selected body and check status. It does not pretend to provide all usable operations, inferred effects or resource duties. Retrieve source and relevant API contracts separately. No resource, concurrency or synthesis feature is introduced by this tool.

Bodyless Core binding declarations have no editable body. Both inspection and
replacement reject them with `E_ENTRY`; they cannot accidentally select a later
function's body.

## Selected function context

The separate read-only context query checks the complete module, then returns an
exact selected body, its resolved parameter/result contracts, direct callee
signatures, caller names and the nominal types needed to understand those facts.
It includes types used inside nested arms and conversions, not only the public
signature. Unlike `api --entry`, it can select private helpers.

```sh
python3 surface/tools/context.py surface/tests/parameters/program.vive --entry join
python3 surface/tools/context.py surface/tests/parameters/program.vive \
  --entry combine --expand join
python3 surface/tools/context.py surface/tests/parameters/program.vive \
  --entry combine --dependencies
python3 surface/tools/context.py surface/tests/resources/loops/program.vive \
  --entry scan --expand ready --core-library surface/tests/resources/loops/provider.vive \
  --lake /path/to/pinned/lake
```

`--expand` adds a named Surface body and its direct dependencies; repeat it to
include another. Every omitted callee body is marked explicitly. Other omitted
functions are counted, and direct callers of the selected entry are named. Read
the complete source when choosing a new operation or assessing a broader change.
This is bounded retrieval, not semantic slicing or an effect summary: a callee's
signature alone cannot tell an agent what that callee does.

Use `--dependencies` when the task requires called helper behavior. It includes
all reachable Surface callee bodies in the first response, without duplicating a
shared callee. Core binding bodies remain external. This follows the checked call
graph; it is not a proof that the response includes every fact needed for an edit.
In particular, caller bodies, tests, user intent and provider behavior may still
need separate retrieval. This option avoids the repeated response cost observed
in [the twelve-task diagnostic](authoring/context-cost.md).

For opaque resources, the query includes declared access modes and configured
trap finalizers, even when the selected body has no explicit call to that
finalizer. It does **not** infer a flow-sensitive custody/terminal-duty map, prove
external completion or grant foreign execution permission. Core binding bodies
remain in their library. Supply the library to validate a resource module; an
invalid module produces no successful partial context. Use ordinary `inspect`
for a parseable scalar module that needs semantic repair.

With `--core-library`, use `--core-query compiled` to select Core's existing
declaration executable; omitted or explicit `interpreted` keeps the default.
Both engines refresh/check the provider before returning context. Failed refresh
does not reuse old declarations. Engine selection changes neither module
admission nor the context revision's source-only scope.

The read-only context command uses the standalone editor’s Surface source
revision. A change to the compiler or an external Core provider leaves that
revision unchanged.

The provider-aware body editor includes the loaded Core source in its revision.
Its single-file publication rule and exit codes are defined in the
[provider editor specification](spec/SPEC.md#provider-bound-editor).
The [provider snapshot study](tests/editing/provider-snapshot/README.md)
records the underlying experiments.

## Explicit provider-bound command

The experimental frontend route reuses the scalar writer without a provider,
and selects the checked resource writer only with an explicit Core library:

```sh
./surface/vive edit inspect client.vive --entry choose \
  --core-library provider.vive --lake /path/to/pinned/lake
./surface/vive edit inspect client.vive --entry choose \
  --core-library provider.vive --lake /path/to/pinned/lake --context
./surface/vive edit apply client.vive --entry choose \
  --core-library provider.vive --lake /path/to/pinned/lake \
  --expect REVISION --body-file body.txt
```

`--core-query compiled` explicitly selects the existing optional declaration
executable for repeated queries. Interpreted queries and full checked rechecks
remain default. First-build and disk costs still apply; see the
[complete workflow measurements](authoring/provider-edits/COMPILED.md).

| Selection | Freshness scope |
| --- | --- |
| No `--core-library` | Original scalar file/module-graph revision |
| Explicit `--core-library` | Complete Surface graph plus Core's ordered canonical provider paths and exact loaded texts |

The provider-bound revision includes private bodies and unused loaded imports;
API fingerprints or ordinary source-only revisions cannot authorize this mode.
Each accepted edit checks the complete new Surface graph and rechecks both
source closures before replacing one root file. Bodyless/imported selectors,
declaration injection, owner leaks and stale dependencies refuse. The existing
single-file lock, permissions, fsync and uncertain-durability behavior remain.
The complete UTF-8 source retains its 64 KiB development limit.

Inspection can return a parseable semantic error for repair. Its exit 0 means
inspection succeeded; check `validation` before treating the source as valid.
Successful application reports `surface-check-passed` and `core_admission: not-run`.
No provider operation, native compilation/execution or foreign grant occurs.
Compiler, foreign implementations, tests and intent remain outside the revision.
Multi-file capture is not atomic; noncooperating writers can race final checks.

The new route writes successful JSON to stdout. Source/edit refusals write
`status: rejected` to stderr and exit 2; Core rejection retains `S_CORE_REJECTED`
and the dependency path. Refresh, I/O, UTF-8, malformed-envelope and old-tool
failures write `status: tool-error` and exit 3, without stale fallback. If the
response fails after replacement, the file can already contain the edit. Inspect
the current source before retrying. The standalone `surface/tools/edit.py`
command keeps its historical exit convention.

For provider-bound inspection, `--context` includes the selected checked
signatures, required nominal types, direct callee contracts and caller names in
the same reply as the body and provider-bound revision. It reuses that inspection's
checked model and final source/provider checks. The default reply is unchanged;
the selected body also remains in its existing context function record. A
semantic error returns `context_status: unavailable-surface-check-failed` and no
context, while preserving the inspection diagnostic. The flag requires
`inspect --core-library`; source-only inspection and `apply` reject it before
queries or writes.

The [frozen command contract](tests/editing/provider-snapshot/PUBLIC.md) and its
actual subprocess/native receivers qualify the existing writer route. The
signature-context option does not add a flow-sensitive custody map, effect or
pending-resource summary, `custody_basis`, foreign grant or behavior proof.
Use the returned ordinary `revision` with the existing `apply --expect` command.

For pure modules, `--dependencies` retrieves each reachable body from its actual
source file. Function records identify that relative `source` and retain
`module_public` visibility separately from `public`, which denotes a root export.
Retrieving a private project's helper body does not make it callable across a
language visibility boundary. The context and editor return the same complete
module-source revision.

`--format source` returns an exact `files` map of the complete loaded Surface
source graph, including unused imports and private bodies. It retains the source
revision, Surface validation status and trust boundaries. It is not minified or
generated source and does not include external Core provider implementations.
The source response has `format: "source"`; the default structured schema remains
unchanged. Both forms validate the entire graph and every selection/expansion.
In-root symlink contents are returned under their logical import filenames, so
the files can be materialized without recreating symlinks. The returned revision
still binds the original checkout; reconstructed physical paths and its revision
may differ even when the nominal contracts and lowered behavior are unchanged.

`--format auto` chooses whichever complete serialized reply has fewer UTF-8
bytes, preferring structured on ties. This uses no tokenizer runtime dependency
and does **not** guarantee fewer model tokens. A full-source response includes
more source than the selected view; its scope is explicit in `files`. Use
`--dependencies` when requesting all reachable bodies in the structured candidate.
Neither form guarantees that user intent, tests or external behavior are present.

```sh
python3 surface/tools/context.py surface/authoring/modules/reuse/surface-modular/client1.vive \
  --entry run --dependencies --format auto
```

Structured context has overhead and can be larger than a short source file.
Measure requests and expansions as well as the initial reply before claiming
agent-token savings. Whole-agent and Surface/Core acceptance remain unmeasured.

## Concurrent work and interruption

Cooperating editor processes in the same checkout serialize through one ignored local advisory lock. They recheck the source revision while holding the lock; two different edits against one revision cannot both succeed. After validation, the writer synchronizes a temporary file, rechecks the source, atomically replaces it and synchronizes the containing directory.

Ordinary editors do not obey this lock. An external write to the entry or a captured dependency detected before replacement rejects; there remains a race between the final check and replacement by an uncooperative writer. Only the entry file is atomically replaced: this is not a multi-file transaction, universal compare-and-swap or a distributed transaction. Different checkouts have separate locks. Coordinate file ownership normally.

Before replacement, a crash preserves the original file. After replacement, the new file may already be visible even if the process exits before replying: inspect again instead of assuming failure. A directory synchronization failure returns `status: applied` with `durability: unconfirmed`, because the visible edit already happened. An abrupt exit can leave an unused `.NAME.edit-*` temporary beside the source; review and remove only that abandoned temporary. The tool refuses source symlinks and files with multiple hard links.

The implementation currently requires POSIX `flock` and directory synchronization, Git and Python. It is tested on this Linux host; Windows support is not claimed. The 64 KiB source budget and all scalar compiler limits remain in force.

## Independent checks

The [file-level tests](tests/component/test_edits.py) cover stale snapshots, declaration injection, invalid syntax/types, a semantic repair, unrelated errors, Unicode comments, permissions, competing processes, an outside edit during validation, failed replacement, exit before publication and directory-sync failure.

The [module tool cases](tests/modules/edit-cases.json) were frozen before their
implementation. [Their replay](tests/component/test_module_edits.py) checks root-only
publication, stale private-body and domain changes, a dependency edit after
validation, exact imported-body retrieval and refused imported-body selection.
These are file/tool checks; the module execution corpus qualifies the separate
Surface-to-Core/reference/native path.

The [native replay](../docs/spec/results/surface-edits.json) edits a private increment helper from `n + 1` to `n + 2`, while retaining a public function that calls it twice. Its independent expectation changes from `n + 2` to `n + 4`, with the appropriate intermediate/domain failures. Both inline and shared emission pass 64 before/after strategy cases through actual Core reference execution and native `-O0`/`-O2`; rejected stale retries preserve the edited source and outputs. The caller's result remains untouched on failure.

```sh
python3 -m unittest discover -s surface/tests -p 'test_*.py' -v
python3 surface/tests/edit_integration.py --cc clang \
  --artifacts /tmp/vive-edit-replay --report /tmp/vive-edit-replay.json
```

Use a fresh artifact directory. Missing Core/native tools fail the replay, rather than counting as successful skipped stages.

## Token-cost result

The [format replay](../docs/spec/results/surface-edit-cost.json) uses all six existing source-pilot tasks. One request selects a function by name; the control matches its complete old body. Both run the same source-revision checks, module validation and atomic writer, producing identical file bytes. The text control is a complete-body matcher, not a general patch tool. Its transport-neutral JSON exists in the research harness; the public experimental entry remains the CLI above.

Including serialized complete-source context, revisions, requests and actual replies, the median named/text token ratio is **0.934** with both measured tokenizers: about **6.6% fewer tokens**. This small result does not justify a new source syntax or a claim of 2x efficiency. Tool schemas, provider framing, reasoning, retries and retrieval commands are excluded; there was no agent authoring study. Both sides edit Surface, so this is also not the required Surface/Core comparison.

```sh
.venv/bin/python surface/authoring/edit_cost.py --report /tmp/vive-edit-cost.json
```

The useful demonstrated property is checked publication under a source revision. Full typed decision contexts, multi-file transactions and whole-agent economics remain Experiment A follow-ups in [the research plan](../docs/research/agent-authoring-and-deployment.md).
