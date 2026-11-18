# Checked body edits

Use this tool when changing a function body while preserving its checked declaration and module context. Start with `inspect`, retain its revision, and pass that revision to `apply`. Run `./dev build` once so the editor can ask the Lean frontend for checked declarations and source ranges. The editor owns the Git revision check and file replacement. [Frontend request client](tools/native_frontend.py)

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

For a [private numeric template](tests/inference/private-numeric-generics/normal-tools/QUALIFIED.md),
select the original authored function name for `inspect`/`apply`. Validation checks
every demanded closed instance before publication. Generated instance names are
not editable source and refuse `E_ENTRY`. Rich context still selects a concrete
function and exposes one authored template body with its closed-instance origins;
the original template is not itself a rich-context or callable API entry.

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

For pure modules, `--dependencies` retrieves reachable bodies from their actual
source files; `module_public` and root-export `public` remain distinct.
`--format source` returns the exact complete loaded Surface graph in a logical
`files` map, including unused imports and private bodies but excluding Core
implementations. Its revision still binds the original checkout.
`--format auto` selects the smaller complete serialized UTF-8 reply, preferring
structured on ties; it does not measure tokens. Neither format includes all
tests, intent or external behavior.

```sh
python3 surface/tools/context.py surface/authoring/modules/reuse/surface-modular/client1.vive \
  --entry run --dependencies --format auto
```

## Concurrent work and interruption

Cooperating editor processes in the same checkout serialize through one ignored local advisory lock. They recheck the source revision while holding the lock; two different edits against one revision cannot both succeed. After validation, the writer synchronizes a temporary file, rechecks the source, atomically replaces it and synchronizes the containing directory.

Ordinary editors do not obey this lock. An external write to the entry or a captured dependency detected before replacement rejects; there remains a race between the final check and replacement by an uncooperative writer. Only the entry file is atomically replaced: this is not a multi-file transaction, universal compare-and-swap or a distributed transaction. Different checkouts have separate locks. Coordinate file ownership normally.

Before replacement, a crash preserves the original file. After replacement, the new file may already be visible even if the process exits before replying: inspect again instead of assuming failure. A directory synchronization failure returns `status: applied` with `durability: unconfirmed`, because the visible edit already happened. An abrupt exit can leave an unused `.NAME.edit-*` temporary beside the source; review and remove only that abandoned temporary. The tool refuses source symlinks and files with multiple hard links.

The implementation currently requires POSIX `flock` and directory synchronization, Git and Python. It is tested on this Linux host; Windows support is not claimed. The 64 KiB source budget and all scalar compiler limits remain in force.

## Independent checks

Run the focused file and module edit suites for publication behavior:

```sh
python3 -m unittest surface.tests.component.test_edits surface.tests.component.test_module_edits
python3 surface/tests/edit_integration.py --cc clang \
  --artifacts /tmp/vive-edit-replay --report /tmp/vive-edit-replay.json
```

The component suites cover stale revisions, competing edits, semantic repair,
root-only publication and filesystem failures. The [native replay](../docs/spec/results/surface-edits.json)
independently checks before/after behavior through Core Reference and native
execution for inline and shared calls. Use a fresh artifact directory; missing
native tools fail the replay. Frozen module cases remain in
[edit-cases.json](tests/modules/edit-cases.json).

## Token-cost result

The [six-task format replay](../docs/spec/results/surface-edit-cost.json)
compares named edits with a complete-old-body text matcher under the same
revision and atomic writer. Its median named/text token ratio is 0.934 with both
tokenizers. This is a format comparison, not a Surface/Core or whole-agent result.
Reproduce with:

```sh
.venv/bin/python surface/authoring/edit_cost.py --report /tmp/vive-edit-cost.json
```

## Checked callable requirements

Source signature reports include a nonempty `effects` list when the checked
contract requires it. This includes declared public bounds and private inferred
transitive requirements. A declared `spawn` bound is still a caller obligation
when the callee currently does no spawning. Pure and explicit-empty compact
reports omit this field; the canonical API retains their annotation distinction.

`./vive package signature ROOT [--entry MODULE.MEMBER]` provides the same compact
header schema for public logical Surface contracts in source packages and root
`.vpkg` artifacts. It includes numeric binders and import/expression hints while
retaining required definitions for compilation. The whole package is admitted
and every required definition validated before selection; this query cannot
rescue malformed bodies, expose private finalizers or grant a native entry.
