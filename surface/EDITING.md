# Checked body edits

Start with the state of the program and the files you need to change.
The [Python wheel](../python/README.md#inspect-edit-and-export-a-function)
includes `vive edit`, `vive context` and `vive package inspect`.

| Task | Tool | What a successful check covers |
| --- | --- | --- |
| Find a shorter spelling for one body line | [`vive inspect --shorten`](../core/design/checked-declarations.md#inspect-a-call) | The selected function keeps the same checked frame and instructions |
| Try shorter spellings throughout a package | [`vive package inspect --edits`](#try-shorter-spellings-in-a-package) | The combined edits preserve the checked declarations and instructions |
| Change a signature and its callers, move a definition, or edit a package | [`./dev edit`](#edit-several-definitions-together) | Admission of the current and proposed programs through Core, plus any Reference checks in the plan |
| Review two package trees before publishing an edit | [Package review](#compare-two-package-trees) | Changed public worker contracts, selected providers and possible callers in either checked graph |
| Replace one body, including a repair to parseable Surface source | [`./vive edit`](#strict-single-file-body-edits) | Surface validation of the new module graph before replacing the entry file |
| Edit a client of a Core provider | [`./vive edit --core-library`](#explicit-provider-bound-command) | Surface validation against fresh provider declarations, with both sets of sources included in the revision |
| Read signatures, callers or callee bodies before planning an edit | [Signature and context queries](#selected-function-context) | A read-only view of the selected source |
| Complete an unfinished expression or branch | [Typed holes](../editors/vive/README.md#typed-holes) | Local suggestions and a joint check of proposed fills in memory |

Run the examples from the repository root after the [Surface build](README.md#start-here). Use `./vive edit --help` or `./vive context --help` for command options. The on-disk editors use Python 3.11+, Git and POSIX file locking. `./dev edit` builds the selected reader on demand. Inspection and `--no-coverage` use `viveEdit` for admission and Reference checks. Default preview and apply also need the proof readers in `viveCoverage`. For unsaved buffers, use the [language server](../editors/vive/README.md#language-server).

## Find the declaration before editing

`vive show quote --project DIR --examples --callers --effects --expanded --json`
reads the checked package. Use an export, a unique procedure name or a
`FILE#NAME` selector. Ask only for the fields you need. Check formal paths,
physical slots, literals, worker types, effects and both exits. Compare
with a known good tree after changing a provider. Equal literals do not
establish default omission. Missing effect annotations or unavailable
bodies do not prove purity.
`--callers` searches local procedures and the graph reachable through
public reexports, including inherent methods. A generic worker that
selects a disposer through its storage can be a caller with an empty
`calls` list: there is no written call site. An unrelated procedure in
an imported package is not a caller in this graph.

For a broken project, use `vive show quote --declared --project DIR --file lib.vive`
or select a standalone file without `--project`. This reads current source,
not a previous successful build. Results are explicitly **unchecked**.
Imports can block body inspection; a recovered header is not permission
to call the procedure. Narrow with `--feature` or `--limit` (1 to 128,
default 32). A name can be ambiguous even within one file. `--limit 1`
limits displayed declarations, not the check for a second match. A type
and a separate `codes` declaration with the same name are two locations.
A variant's generated codes do not add a second source location. Check
`status` and `truncated` before using the location. After repair, query
the checked package again.

## Try shorter spellings in a package

Use `vive package inspect ROOT --edits changes.json` before applying a
batch of edits. It works with the installed wheel and leaves the sources
untouched. For example, suppose `lib.vive` starts with these two lines.

```vive
fn price(x:u8) -> due:word
  due = word(x)
```

Since `due` already has type `word`, a bare `x` widens to the same value.
Put this proposal in `changes.json`.

```json
[{"file":"lib.vive","start":35,"stop":42,"text":"x"}]
```

Paths are relative to the package directory. The offsets count Unicode
characters from zero up to, but excluding, `stop`. Use the offsets
from the original file for every edit.

- `trials` reports each proposal in input order. `true` means the
  body lowers identically at every use of that source span. `false`
  means at least one use changed or was refused. `null` means the
  reader couldn’t try that span.
- `selected` lists the indices of successful, disjoint proposals.
  The leftmost edit wins an overlap. Input order breaks ties.
- **Check `joint` before applying the selection.** The compiler
  reads the selected edits together and compares the resulting
  declarations, frames and instructions with the originals. Source
  positions and completion ranges follow the edited text. Existing
  names at authored labels must still refer to the same places.
  If the comparison fails, read `reason`.

Here the result contains `"trials":[true],"selected":[0],"joint":true`.
Save the complete successful report, including `proposal`, outside the
sources. Review the exact selected spans and their original text.

```sh
vive package inspect ROOT --edits changes.json > review.json
vive package inspect ROOT --proposal review.json
vive package inspect ROOT --proposal review.json --apply
```

A preview writes nothing to the sources. Applying rechecks the same
selection and joint result against the compiler, manifests, source,
providers and dependencies. Use the same flags, including `--locked`
when applicable. Regenerate stale reports; do not edit their revision.
A revision detects stale input, not who approved a change. Publication
replaces individual files, not an atomic multi-file transaction.
For an intentional change of behavior, use the
[editor](#edit-several-definitions-together).

Add `--explain` to see why individual proposals failed or couldn’t
be tried. For the `price` example, add a second proposal at the same
offsets with `"text":"0"`. Run
`vive package inspect ROOT --edits changes.json --explain`.
The `reasons` object contains one entry.

```json
{"1":{"file":"lib.vive","line":2,"column":9,"procedure":"price",
      "kind":"instruction","reason":"Lowered body row 1 differs ('int.bits' became 'set')."}}
```

Keys are zero-based proposal indices. The line and column locate the
start of the original span, counting from one in Unicode characters.
For shared source, `procedure` identifies a failing use when available.
Successful trials have no entry, even when they overlap. A joint
failure still has its own `reason`.

- For `mapping` inside a fragment, select the literal part of the row.
  For example, try replacing `(0)` with `0` in `guard flag != (0)`. The reader
  follows its column when a caller substitutes a longer name for `flag`.
- For `unmatched` or `scope`, try a span inside one logical function.
  Use the editor to check a change to the expansion itself.
- For `reader`, fix the reported syntax or binding error. For `header`,
  compare the signature with the original.
- For `locals`, `instruction`, `labels` or `declaration`, inspect the
  reported difference. A different lowering alone doesn’t establish
  that the program behaves differently.

With `--allow-local-renaming`, private locals in a logical body without
authored labels may differ in spelling, including nested locals named
in diagnostics. For example, two assignments
to `first` and `last` can become `first last := base, base + count`
if the tuple creates the same slots in the same order. The joint check
compares the typed frames and instructions, including refusal paths.
Public names and captures keep their spelling.

For example, consider `let amount:word = word(x)` followed by
`amount += 1`, with `x:u8`. Either `amount := word(x)` or
`let amount:word = x` keeps the increment at word width. Combining
both edits gives `amount := x`, which refuses to increment at 255.
The two individual trials succeed and the joint check rejects the batch.

An edit can start on a logical function's first line and continue
through its body. To bind a frequently used input field, propose the
opening and its uses in one span. For example, replace
`fn width(row:&Bounds):word => row.last - row.first` with
`fn width(row(first last):&Bounds):word => last - first`.
The compiler reads the new header with the original namespace,
type names and parameter defaults at each use of the declaration.
The parameter names, types, permissions, results and refusal
signature must match. Existing names at labels must still refer
to the same places. An unchanged fragment between the opening
and a field access can stay in the span if every changed line
has a unique authored location in each expansion. Inside a namespace,
keep the group's indentation on each new line in the replacement.
You may start the span at the header's first token or include its
leading spaces. Headers containing substituted tokens still need a
full package edit.

Within a fragment body, propose an edit in the original spelling.
For example, in `guard v != (0)` the span ` != (0)` can become ` != 0`
even when different expansions supply different names for `v`.
Keep the span clear of substituted inputs so the reader can check
the operators and retain the bindings on either side.

## Edit several definitions together

Choose the outermost caller file or package as the root. The editor checks every proposed replacement together, so you can change a helper's parameters and update its callers in the same plan. If another package consumes the helper, check that package as a root too.

### Try a move

Here `step` inherits wrapping arithmetic from its file. Moving it to `main.vive` puts it in a file with checked arithmetic by default. The plan changes `go` to call the local `step` and tests it at the largest word, where adding one must wrap to zero.

```sh
d=$(mktemp -d)
printf 'arithmetic wrapping\npub fn step(x:word):word => x + 1\n' > "$d/helper.vive"
printf 'import "helper.vive"\npub fn go(x:word):word => helper.step(x)\n' > "$d/main.vive"
./dev edit inspect "$d/main.vive" step go > "$d/before.json"
cat > "$d/plan.json" <<'PLAN'
{
  "edits": {"helper.vive::step": {"move_to": "main.vive"},
            "main.vive::go": {"body": "=> step(x)"}},
  "checks": [{"entry": "go", "inputs": ["18446744073709551615"],
              "expect": {"status": "ok", "result": 0}}]
}
PLAN
./dev edit preview "$d/main.vive" "$d/before.json" "$d/plan.json" --no-coverage
```

The preview reports a move to `main.vive::step` and a passing Reference check with result 0. It leaves the files unchanged. Apply reruns the checks against the files on disk. Omit `--no-coverage` to include the full proof reports.

```sh
./dev edit apply "$d/main.vive" "$d/before.json" "$d/plan.json" > "$d/applied.json"
cat "$d/main.vive"
```

The reply in `applied.json` has `status: applied` and proof coverage for both procedures. The moved definition has an explicit `[wrapping]` on its header. Review the [call and contract report](#read-the-result) when a move could change how other names resolve.

### Construct a plan

1. Run `./dev edit inspect ROOT` to list loaded files and editable definitions. `ROOT` accepts a standalone `.vive` file, a package directory or a manifest. Repeat `--feature NAME` for selected package features on inspect, preview and apply.
2. Run `./dev edit inspect ROOT SELECTOR …` to generate the `edits` object. A selector is `path::name` relative to the root directory. Inspection also accepts a unique unqualified name. Select a package interface and its implementation separately. For numeric instances, select the authored definition. Foreign bindings without bodies, generated instructions and archive contents have no editable source.
3. Preserve each row's `expect`. Inspection admits the whole program and reads contracts for your selections and their direct callees. Each `expect` includes those contracts, the old header and body, and the resolved arithmetic. A framed function’s `logical.edits` lists the inputs it has permission to change, even if the current body leaves them untouched. For a numeric template, the contract covers every demanded instance. A row containing only `expect` pins that definition. Include a callee this way if your change depends on its body. An unrelated private edit can coexist with the plan, and admission still checks any new callers.
4. Write the operations in a second plan using the same selectors, or add them directly to the inspected rows. Include optional `checks` as in the move example. Supply an independent expected observation for each input. Encode large integers as decimal strings to preserve precision across JSON clients.
5. Preview and apply with the same plan files. Use `-` for a plan on standard input. Across all plans, each selector needs one `expect` and can have one set of operations. Keep paired operations such as `header` and `body` in the same row. Different revisions or different sets of operations for one selector produce `E_CONFLICT`.

| Operation | Replacement |
| --- | --- |
| `body` | One body in the form shown by `expect.body`. Keep the indentation or the leading `=>` shown there. Parameter and result defaults belong to the header. |
| `header` | A header including any visibility modifier and its separator from the body. May accompany `body`. |
| `declaration` | The whole named definition. For a new definition, use `expect: null` and select a loaded destination file. |
| `move_to` | A different loaded file. May accompany `body`. The editor makes inherited logical arithmetic explicit when moving the definition. |
| `delete: true` | Remove the definition. The proposed program must still supply configured package targets. |

For `fn count(x:word) -> n:word, flags:word=u8.max => x`, set `body` to
`=> x + 1` to change the first result. The default for `flags` remains 255.

To test the current program, preview a plan with an empty `edits` object and your `checks`. Include the saved inspection as a second file if the tests depend on specific revisions. When no files change, the editor runs the checks on the current admitted program.

Each check takes [typed JSON inputs](BUILDING.md#pass-inputs-to-an-entry). Use JSON Booleans and numbers, quoting integers outside the safe integer range. Records, variants and arrays can appear directly. The observation uses the positional CLI's numeric scalar outputs and typed aggregates. In the editor's report, large integers are decimal strings. An expected refusal can include the procedure's `error` payload and edits. A fault or a binding error always rejects the plan.

The plan addresses declarations in loaded files. Make import or manifest changes through ordinary source editing before inspecting the resulting program.

### Read the result

| Field | What to inspect |
| --- | --- |
| `files`, `checked` | The files selected for replacement and the broader set of admitted files and procedures |
| `moved`, `arithmetic` | Destination selectors and resolved arithmetic modes |
| `changed_contracts` | Before and after values for changed fields such as named slot types in `logical.slotTypes`, slot occupancy, loan origins, ordered exits, effects and permissions |
| `changed_calls`, `affected_callers` | Changed call targets and transitive callers found across both graphs, including possible dispatch targets |
| `proofs` | The `./dev coverage` reports for edited bodies and affected public procedures. Read the selected graph, assumptions and unsupported sites. With `--no-coverage` on preview or apply, this field is `null`. The editor still admits the program and runs every Reference check. |
| `tests.reference` | Expected and actual Reference observations. A mismatch or unsupported input rejects the plan. An empty list means the plan supplied no behavioral checks. |
| `tests.native` | Affected manifest tests. Run them separately using the [package test workflow](../core/design/packages.md). |

A body edit can change a generic requirement without changing the header.
For an exclusive slice, inspect `requirements` under `changed_contracts`.
If a pair has several generated workers, inspect each entry in `instances`.
Changing a comparison from `n == 1` to `n == 128` can exclude an `i8` caller.

The editor returns JSON on stdout and exits 0 on success. A rejected plan exits 2 with a diagnostic on stderr. For `E_STALE`, inspect the changed revision fields and reconstruct the affected rows. For `E_ADMISSION`, look at `phase` to locate the diagnostic in the current or proposed source. For `E_REFERENCE`, compare `actual` with `expect`. Editor I/O and process failures exit 3. See [interruption and recovery](#concurrent-work-and-interruption) if a write was in progress.

[Plan implementation](tools/batch_edit.py) · [Compiler session](../core/Vive/Editor/Edits/Session.lean) · [Proof reports](../core/Vive/Editor/Edits.lean) · [Batch integration cases](../core/tests/integration/tooling/edits.py)

## Compare two package trees

From a checkout with `packageCore` built, give the previous and proposed
package directories to `python3 -m surface.tools.package_review OLD NEW`.
Use the same package name and version. Repeat `--feature NAME` for the
features to enable in both trees. The reader uses a temporary cache and
does not publish edits. Both trees must pass admission, including any
pinned contracts. Use copies rather than editing a deployed tree.

Read `changed_contracts` first. The keys under each public name are changed
fields from `vive package contract`, including separate `frame.success` and
`frame.refusal` slots when those change. Lists preserve order. A missing
field differs from an empty list. `--check-contracts` returns 1 for any such
difference, including an addition. Unreadable, rejected or stale inputs
return 2 instead. Without the flag, a successful comparison returns 0.

`changed_effects` compares the compiler's public worker summaries.
For a procedure with an exclusive slice, read the principal worker's
summary under the exported name, including a reexport alias.
For example, a change from 0 to 1 in `during.writes` adds the first input
to the possible write set. These are masks, not counts. `during` includes
paths that never return. A null refusal summary is different from a
reachable refusal with no writes. Allocation and external calls are
possibilities, not measured costs. A missing worker summary cannot certify
absence of effects. The contract flag does not gate optimizer summaries.

Add `--explain-calls` to inspect `changed_direct_calls` when a forwarding
edit keeps the same signature. Read the `before` and `after` lists for
each changed caller. `pc` is the checked instruction index, `slots` are
the physical arguments in callee order, and `success` and `refusal` are
continuation indices. `places` identifies the caller's frame arguments at
those positions, with null for local slots. For example, changing
`charge(..)` to `charge(.., fee: base)` can replace `[base, fee]`
with `[base, base]` even if both procedures keep their public types.
`windows` and `types` retain the checked selections.
A callee can move even when its short name stays the same. Slot numbers
include temporaries and can change after an unrelated edit. This is not
a source evaluation trace: indirect calls, inlined operations and bodies
unavailable in an archive need separate review.

Add `--explain-steps` when you need to distinguish a forwarded byte
addition from an addition widened to a word. `changed_steps` compares
available checked bodies by worker, physical `slot` and instruction `pc`.
Read an integer operation's `fn`, `src` and `dst` to check wrapping,
signedness and bounds, then follow `yes` and `no` for its continuations.
Look for `loanFrom` on a changed borrowed result and `binding` on a
changed input. `inputs` counts argument slots including vacant outputs;
`success` and `refusal` list the declared live names on each exit.
A missing side of a code or slot row means the index exists on only one
side. Insertions can shift later indices. A body becoming unavailable
can look like a removal. This is a structural comparison, not an
execution trace or a proof that unchanged slots have the same values.

Check `changed_providers` even if the public contract stayed fixed.
`changed_workers` compares origins, checked bodies, call edges and the
worker selected for each bound type tuple, including private targets.
It follows checked record layouts through fields and type arguments.
Changing a private `Cell` can change the result of `width<Cell>()`
even when the open worker's instructions have not changed. The review
also compares a disposer selected by a fixed storage argument even
when another type parameter is open. This does not establish that a
particular execution stored or disposed of a value.
`affected_callers` walks the previous and proposed graphs,
including dispatch alternatives. Names use the declaring file and source
name; a move can appear on both sides. This is a review list, not an exact
native rebuild plan. Run the review with each consuming package as root.

An empty diff is not a proof of equivalence. This compares public procedure
facts, not every type, external implementation, allocation count or ABI
setting. Use the batch editor for proof coverage and Reference checks,
then test both warm and clean native builds against independent expectations.

## Preview checked spacing

For a standalone function file without imports or a module header, run
`python3 -m surface.tools.format_preview FILE` with the same package
compiler as the two-tree review. The command prints a proposed source
on stdout. Keep the input separate from redirected output. Invalid
input or a changed checked program exits 2 without a preview.

This experiment normalizes spacing inside parentheses, around commas
and around `:=`. It leaves indentation, comments, quoted text and
the attachment of type arguments alone. Standalone mode compares both
versions as `lib.vive` in isolated packages.

For an imported file or a module header, run
`python3 -m surface.tools.format_preview --package ROOT FILE`. Both
paths are relative to the working directory. Select a direct `.vive`
path in the checked package. The preview stages admitted inputs only,
uses the default features and checks the result against the original
package, including sibling imports, nested source dependencies and SDK
modules. It rejects stale inputs, unselected files, provider-bound targets,
binary dependencies and local dependencies outside the tree. Keep local
dependency paths relative to their manifests. Neither mode runs proofs,
compares native binaries or certifies a template in every caller.

## Strict single-file body edits

Use `./vive edit` to replace one handwritten function body in the entry file. Preserve the indentation shown by `inspect`. For an inline body, include the leading `=>`. For an imported function, edit the file that defines it.

If inspection reports `E_ENTRY` for a framed `fn` or `proc`, use [`./dev edit inspect FILE NAME`](#edit-several-definitions-together). A binding declaration without a body has nothing to replace.

This example repairs a module whose body refers to an unknown name. Inspection can recover the body and revision because the source parses. Pass the returned revision to `apply` with a UTF-8 file containing the complete replacement body, then run the repaired program.

<!-- vive:run -->
```sh
d=$(mktemp -d)
cat > "$d/echo.vive" <<'VIVE'
module echo
pub fn echo(n:word):word => missing
VIVE
./vive edit inspect "$d/echo.vive" --entry echo > "$d/inspection.json"
revision=$(python3 -c 'import json, sys; print(json.load(sys.stdin)["revision"])' < "$d/inspection.json")
printf '=> n' > "$d/body.txt"
./vive edit apply "$d/echo.vive" --entry echo --expect "$revision" --body-file "$d/body.txt" > "$d/applied.json"
./vive run "$d/echo.vive" --entry echo --inputs 7
```

```json
{"status":"ok","result":7}
```

Compare `inspection.json` with `applied.json`. Inspection reports the unknown name. Applying the repaired body returns the new revision. Reusing the old revision yields `E_STALE`.

## What a successful edit means

For the single-body command, `validation: surface-check-passed` covers the entire resulting Surface graph. A malformed fragment, an extra declaration, a stale source or a remaining semantic error prevents replacement. If an import resolved to a different file during validation, the editor reports `S_STALE`. Inspect again after the files and symlinks settle. Only the selected body changes. The writer preserves the surrounding text and file permissions.

A successful edit reports `core_admission: checked`. Follow it with an [execution check](TESTING.md) of the intended result. The [batch command](#edit-several-definitions-together) uses a separate revision format.

| Single-body selection | What `--expect` covers |
| --- | --- |
| One file without imports | Git blob identity of the exact bytes |
| Module with imports | Loaded relative paths and exact Surface texts, including private bodies and unused imports |
| Explicit `--core-library` | Surface sources, ordered provider paths and exact texts, and the targets of redirected imports, including Surface files linked into one Core module |

A private helper can change behavior while its public signature stays the same. Inspect again when a covered source changes. The revision excludes the toolchain, foreign implementations and tests.

## Explicit provider-bound command

Pass `--core-library FILE` for each provider in the same order to both `inspect` and `apply`. For example, `--core-library step.vive --core-library std.words` selects a local file and an installed module. Both bodies resolve their `import proc` declarations against the same selection. [Edit and run a two-provider client](tests/component/test_edit_command.py)

This read-only example requests the signatures and caller of `choose` alongside its body and combined revision.

```sh
fixture=surface/tests/editing/provider-snapshot/fixtures
./vive edit inspect "$fixture/client.vive" --entry choose \
  --core-library "$fixture/provider.vive" --context
```

Look for `context_status: checked-signatures` and `revision_scope: surface-source-graph-and-core-provider-closure`. If Surface validation fails, inspection returns a diagnostic with `context_status: unavailable-surface-check-failed`. Use `--context` only for inspection with a provider. To apply, use the combined `revision` with `--expect` and `--body-file` as above, keeping the provider argument. The [provider example](tests/editing/provider-snapshot/README.md) edits and runs a client that acquires and closes a resource.

By default the Surface frontend reads the provider. Select `--core-query interpreted` or `--core-query compiled` to prepare a separate declaration reader with Lake. Setting `--lake PATH` or `LAKE` selects the interpreted reader unless you request the compiled one. The editor uses the same reader throughout the command. It loads the provider before checking the client and reloads it before returning the inspection or replacing the body. Neither read executes provider operations. See the [provider editor contract](spec/SPEC.md#provider-bound-editor) and [query cost study](authoring/provider-edits/COMPILED.md).

For either single-body mode, `./vive edit` returns JSON on stdout with exit 0 for successful inspection or application. Read `validation` on inspection. A source or edit refusal exits 2 with `status: rejected` on stderr. A Core refusal carries `S_CORE_REJECTED` and the dependency path. A refresh, transport or I/O failure exits 3 with `status: tool-error`. Existing scripts invoking [`surface/tools/edit.py`](tools/edit.py) directly receive exit 2 for both refusals and tool errors.

## Selected function context

Imported types use the caller’s local names. If a type appears only in a
provider signature, context qualifies it with its declaring module name.
If the provider has no module header, the project editor uses the type's
qualified public name, such as `pairs.types.Choice`, when available.
A standalone file uses the filename without the extension. For example,
a finalizer from `provider.vive` can take a `provider.Ticket` even if
the caller imports only the operations.

Use a [signature query](README.md#find-how-to-call-a-procedure) for call syntax. In a source checkout, use `./vive context` to read a function and its helpers. It checks the module and returns the selected body, parameter and result contracts, direct callee signatures, caller names and relevant nominal types. For example, `combine` calls the private helper `join` in the [parameter fixture](tests/parameters/checked.vive).

```sh
./vive context surface/tests/parameters/checked.vive --entry combine --expand join
```

| Option | Information returned |
| --- | --- |
| `--expand NAME` | Include another named Surface body and its direct dependencies. Repeat for additional bodies. Omitted bodies are marked explicitly. |
| `--dependencies` | Include all reachable Surface callee bodies, with each shared helper returned once. |
| `--format source` | Return every loaded Surface file in a logical `files` map, including private bodies and unused imports. |
| `--format auto` | Choose the shorter of the structured and source responses by serialized UTF-8 byte length, preferring structured on ties. |
| `--core-library FILE` | Repeat for each provider. Check their declarations in the same frontend request as the client. Resource context includes declared access modes and trap finalizers. |
| `--core-query interpreted` or `--core-query compiled` | Read declarations for `--core-library` with a separate Lake tool. `--lake PATH` or `LAKE` also selects an external query and defaults to interpreted mode. |

In a source reply, `redirects.local` and `redirects.library` list any
imports that resolved to other files. Each target is relative to the
requested file’s directory. If `units.vive` links to `impl.vive`,
`files["units.vive"]` gives the text and `redirects.local["units.vive"]`
gives `impl.vive`. A copy that drops the link can change the reported
issuer of a public declaration and the editor revision. Review relative
paths before recreating links in another directory.

The structured reply describes the types in each signature and the named
types of checked intermediate values in each selected body. For example, if a
callee narrows an integer through a private domain, expand its body to see
that domain. Omitted bodies contribute only their signatures.

As in `api`, an entry in `domains` gives inclusive `bounds` for an interval or
`storage` for a fixed-width domain. A visible caller alias such as `u.Count`
is the key. The `nominals` array describes records, variants and resources
with their readable fields and cases in declaration order. Look in
`payloadNames` for a case's named arguments and in `fieldDefaults` for
values that the caller can omit. For typed `..0`, `emptyValue`
lists the readable overrides from `derive zero`. For a record, `selections` pairs each
selected name or `*` with the child that stores the fields. A type's
`order` lists its marked comparison fields. If you cannot construct the
type, see `permissions` for operations such as `ord` and `copy` and the
type parameters they constrain. Its `layout` entry covers `sizeof` and
`alignof`. Opaque fields
and internal task tickets stay hidden. For a transparent type used in a
signature, `aliases` gives its parameters and resolved type. For fields
with a parameterized alias, see `fieldTypes` on the record or variant and
`target` on aliases that refer to the application. A named
packed view exposes its field layouts in `packets`.

A standard import keeps the same logical path at every depth. For
example, a caller of `std.words` sees its dependency on `std.option`
as `std/option.vive`. If a quoted import points to the same file through
a symbolic link, the editor tracks both paths. Replacing the link with
a local copy changes the selected file even when the contents are
identical. Swapping two links also changes the revision. If
`a.vive` and `b.vive` exchange targets, `a.step()` can call a
different procedure even though the set of source files is unchanged.
Inspect again before applying the edit.

To inspect a standard module, use its dotted name. The file spelling
`std/search.vive` checks the working directory first, and
`./std/search.vive` requires the local file. When a client imports
both `std.search` and `"./std/search.vive" as local`, its revision
covers both sources. In both context formats the installed file appears
under its physical path relative to the client. If both modules define
`lower_bound`, each has a separate `file::lower_bound` target.

The installed `binary_search` calls `lower_bound`, which delegates to
`search_bound`.

```sh
./vive context std.search --entry binary_search
./vive context std.search --entry lower_bound --expand search_bound
```

The context query uses the same source snapshot for the selected bodies and the revision. When a Core file imports a value module, the snapshot includes the Core providers selected by that module. If the query reports `S_STALE`, a file or an import changed during the query. For example, a new local library can take precedence over a bundled one. Inspect again to read the new source.

Use the names in the report with `--entry` and `--expand`. The query also
accepts visible import aliases. For example, after `import units as u`,
`--entry u.inc` selects the imported `inc` definition. The returned `entry`
is its key in `functions`, even when several aliases name the same function.

You can select a private helper or a concrete template instance. The query reports module visibility separately from root exports. Its revision covers Surface source even when a provider supplies checked declarations. Use [provider-bound inspection](#explicit-provider-bound-command) to obtain a revision covering both sources. Read provider implementations and caller bodies separately when behavior depends on them. For resource protocols, consult the [resource guide](RESOURCES.md) for duties across control-flow paths.

### Framed procedures

For a logical `fn` or physical `proc`, the query checks the linked Core program before returning the selected declarations. For example, inspect the private helper that both parallel branches of [`outcomes`](../core/std/tests/sync/results.vive) call.

```sh
./vive context core/std/tests/sync/results.vive --entry outcomes --dependencies
```

Each logical parameter lists its name, type, passing mode and, when declared, its default as a decimal string. The `arm` entry takes a `Job`. Its `success` role is `ok:Accepted` and its `failure` role is `error:Rejected`. For a physical procedure, `frame` lists the declared entry and exit slots. `header` and `body` preserve the authored spelling when the procedure has its own definition. For a generated procedure, inspect the indicated source or use `--format source`.

Imported procedures use selectors such as `helper.vive::step` to distinguish private names in different files. A relative path can include `..` when an import lives above the entry directory. `--dependencies` follows direct checked calls. For an indirect method, concrete type arguments select the implementation.
The query identifies the method contract and, when present, its `interface`
and `method` names. For example, in
`./vive context std/accumulate.vive --entry accumulate_bytes`, the direct
callee is the `push` method of `Accumulate`.

When a selected procedure comes from a declaration family, its `family`
key points to the original source in `families`. For example, the two
[popcount procedures](../core/std/bit_count.vive) share one definition.

```sh
./vive context std/bit_count.vive --entry bits_count_ones --expand bits_count_ones32
```

The shared declaration is unexpanded. Use `--format source` to read the
`instantiate` lines that supply the different masks and shifts.
For `static for`, the key uses the file and header line. The declaration
includes the selection and its body. Try
`./vive context std/ambient_f32.vive --entry ambient_f32_add`.

In a [mixed module](../core/tests/integration/typed_modules/mixed.vive),
`--dependencies` follows calls in both directions. Here the logical `test`
calls the value function `round`, which calls the private logical `next`.

```sh
./vive context core/tests/integration/typed_modules/mixed.vive --entry test --dependencies
```

The reply includes the `Temp` domain, the value signature of `round` and
the logical success roles of `next`. Selecting `round` also checks the
linked Core program. A value-only file that imports a place procedure
uses the same check.

## Checked callable requirements

A declared `!{spawn}` bound remains a caller obligation even when the current body never launches a worker. In the [effects example](tests/queries/package-signatures/effects-source.vive), `run` calls a private relay that inherits the obligation from `leaf`.

```sh
./vive signature surface/tests/queries/package-signatures/effects-source.vive --entry run
```

Use `./vive signature ROOT --entry MODULE.MEMBER` for an exported declaration in a source package or its `.vpkg`. The row identifies the defining file, public labels and suggested import and call. An inferred loan keeps the visible type alias and the input’s declared path. For example, an exported result `Span@left.src` borrows from `left.src` even if the implementation calls that input `here`. See the [package signature example](README.md#find-how-to-call-a-procedure).

## Concurrent work and interruption

The editors share an advisory lock within a checkout. They stage and synchronize replacements, recheck captured sources and import paths, then rename files. If a bundled import relies on a missing local file, the batch editor rechecks that path. A new local override invalidates the edit with `E_STALE`. External writers can race the final recheck. Each rename replaces one file atomically. A batch can be partially visible to another reader, and a crash can leave a partially installed batch.

| Event | Recovery |
| --- | --- |
| Preview succeeds | Apply when ready. Preview reserves no files, so apply checks the current program again. |
| A rename fails during a batch | The writer attempts to restore earlier replacements. If recovery fails, the diagnostic names the retained originals. Inspect those files before retrying. |
| The process stops or its reply is lost | Read the destination files and inspect again. A replacement can be visible before its reply. An abrupt exit can leave a `.NAME.edit-*` temporary beside a source file. |
| `status: applied` with `durability: unconfirmed` | The rename succeeded and directory synchronization failed. Check the visible file before retrying. |

Read-only `context` accepts a regular entry with multiple hard links, as in some Python wheel installations. The single-body writer requires a regular entry file with one hard link and refuses a symlink as the entry. Separate checkouts have separate locks. Coordinate writes to shared source files.

## Independent checks

After an editor change, run the affected example from inspection through application. Check the resulting source and its behavior. Keep the fields, exit codes and recovery advice here aligned with the [provider-bound specification](spec/SPEC.md#provider-bound-editor) and the [integration cases](../core/tests/integration/tooling/edits.py).

For the batch editor, run the [integration cases](../core/tests/integration/tooling/edits.py) after building both readers. They exercise stale revisions, coordinated caller updates, cross-file moves, package interfaces and rollback.

```sh
./dev build viveEdit viveCoverage
python3 core/tests/integration/tooling/edits.py
```

For the single-body editor, run the component tests and then the native replay. The replay needs a system Clang with C library headers and a fresh artifacts path. If Lean’s bundled Clang comes first on your `PATH`, supply the system compiler’s path with `--cc`.

```sh
python3 -m unittest surface.tests.component.test_edits surface.tests.component.test_module_edits
replay=$(mktemp -d)
python3 surface/tests/edit_integration.py --cc clang \
  --artifacts "$replay/artifacts" --report "$replay/report.json"
```

The replay checks independent expectations before and after an edit through Core Reference and native execution at O0 and O2, for inline and shared calls. The [retained replay](../docs/spec/results/surface-edits.json), [module cases](tests/modules/edit-cases.json) and [provider snapshot study](tests/editing/provider-snapshot/README.md) record their own inputs and coverage.

## Token-cost result

The [six-task format replay](../docs/spec/results/surface-edit-cost.json) compared a named edit with matching the complete old body under the same revision and writer. The median named/text token ratio was 0.934 for both tokenizers. The comparison measures the serialized edit format. See [token accounting](TOKENS.md) for the separate whole-task evaluation. To replay the [format study](authoring/edit_cost.py), run the following in a Python environment with `tiktoken` and its `o200k_base` and `cl100k_base` encodings available.

```sh
replay=$(mktemp -d)
python3 surface/authoring/edit_cost.py --report "$replay/report.json"
```
