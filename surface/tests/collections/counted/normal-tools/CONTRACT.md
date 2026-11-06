# R3 ordinary tool/edit follow-through (proposal; unrun)

Root owns promotion and execution. This packet was authored by source review
only: no compiler imports, target tools, queries, builds, tests or runtime observations.
Freeze it before the first target invocation. Future authored commits use
`type(scope): imperative summary`; no commit is authorized here.

Use count candidate `07353f6a435d7b3b212a5e0edba45b09fb505722`,
`surface/tests/collections/counted/candidate.vive`, blob
`522083767249dc67adabbb625df11613dc0d3fa3`. The old direct while source is
`surface/tests/collections/direct/candidate.surface.vive` at the same revision,
blob `1124e1070c8d31e8f88eaeb9b31d37dfccbcf006`. `case.json` freezes the
four authored replacements and the complete replacement brace body. Preserve
the prefix, suffix, UTF-8 bytes, final LF and public API. The successful edited
file must equal the entire frozen count candidate, not a normalized AST.

## Existing commands and isolation

Use one fresh `source.vive` copy and independent provider copy for each engine
`interpreted` and `compiled`. Supply absolute ROOT, PYTHON, LAKE, SOURCE,
PROVIDER and BODY paths; run from ROOT. PROVIDER is the copied actual
`core/std/owned_vector.vive` with its full current checked import closure and
relative paths preserved (a copied `core/` tree is sufficient). Never change a
shared provider or copy its root alone. Save the actual Source producing Git
revision, coherent Core build receipt/tree, tools, argv, exit/streams, exact
inputs, provider closure/declarations and all attempted commands before checks.

These are command templates, not commands run by this author:

```sh
"$ROOT/surface/vive" check "$SOURCE" --core-library "$PROVIDER" --lake "$LAKE" --core-query "$ENGINE"
"$ROOT/surface/vive" api "$SOURCE" --core-library "$PROVIDER" --lake "$LAKE" --core-query "$ENGINE"
"$ROOT/surface/vive" api "$SOURCE" --entry run --core-library "$PROVIDER" --lake "$LAKE" --core-query "$ENGINE"
"$PYTHON" "$ROOT/surface/tools/context.py" "$SOURCE" --entry run --format structured --core-library "$PROVIDER" --lake "$LAKE" --core-query "$ENGINE"
"$PYTHON" "$ROOT/surface/tools/context.py" "$SOURCE" --entry run --format source --core-library "$PROVIDER" --lake "$LAKE" --core-query "$ENGINE"
"$PYTHON" "$ROOT/surface/tools/context.py" "$SOURCE" --entry run --format auto --core-library "$PROVIDER" --lake "$LAKE" --core-query "$ENGINE"
"$ROOT/surface/vive" edit inspect "$SOURCE" --entry run --core-library "$PROVIDER" --lake "$LAKE" --core-query "$ENGINE"
"$ROOT/surface/vive" edit apply "$SOURCE" --entry run --expect "$REVISION" --body-file "$BODY" --core-library "$PROVIDER" --lake "$LAKE" --core-query "$ENGINE"
```

At the reviewed revision `surface/vive` has no `context` subcommand. The existing
public context script above is also the R2 normal-tools route. A CLI alias, if
desired, needs a separate explicit change; do not count an argparse refusal as
context qualification. No private `include_context` or weakened recheck mode is
needed. Inspect normally returns no context object.

## Sequence and expected refusals

1. On the while copy run check, both APIs, all three contexts and inspect.
   Require the literal contracts in `case.json`, including exact authored body,
   closed targets/access roles and Source-only context revision. Save old edit
   revision. Copying files, not hard links, is required by the ordinary editor.
2. Apply the frozen count body using that revision. Require `applied`, normal
   whole-Source validation and exact count-file bytes. Re-run check, both APIs,
   all contexts and inspect. APIs stay equal; context and edit revisions change.
   The header/provider and physical Report4 remain unchanged.
3. Reuse the old while revision with the valid count body: exit2 `E_STALE`, no
   write. With the current count revision separately try each frozen invalid
   body: index assignment is `S_CONTROL`; consume-before-continue is
   `S_RESOURCE`. Both exit2, no applied payload or products. An old revision
   would mask the semantic check, so do not use it for these two controls.
4. Source freshness neighbor: after a fresh count inspect, externally prepend
   one LF to the isolated Source, then submit the valid count body with the
   saved revision. Require `E_STALE` and preserve exactly the externally edited
   bytes/stat state. Restore by making a new independent count copy and inspect
   again; do not reuse that stale revision for the provider neighbor.
5. Provider freshness neighbor: on that fresh pair save inspect revision, then
   prepend one LF to the copied provider root, preserving imports and interface.
   Check/API/contexts must still succeed; full context replies stay equal to
   their pre-provider-edit counterparts. Old combined edit revision refuses
   `E_STALE` without Source writes; fresh inspect has a different provider and
   combined revision. This is provider-source freshness, not foreign-code or
   compiler authentication.

For every refusal compare Source bytes, mode, inode, size and mtime_ns before
and after the attempted tool call (external mutation occurs before the saved
comparison). Preserve provider bytes too. The task directory must gain no
generated Core/map/C/binary products. Save raw failures before any correction;
an environmental/tool error is a failed gate, not the expected refusal. Use
explicit checks under normal Python and `-O`, not Python `assert` statements.

Context is signature/body context, not custody facts: retain `core_admission:
not-run`, no flow-sensitive obligation map and Source-only revisions. Editor
revision binds full Source/provider closure through `provider-bound-edit-v1`,
not compiler, foreign implementations, tests or intent. Publication remains the
ordinary single-file editor boundary; no new filesystem transaction or captured
worker authority follows. See `surface/tools/{context,resource_edit,
provider_snapshot,edit_command}.py` for the existing protocol.

## One edited-client runtime handoff

After successful edits in both engines, hand the compiled engine's exact edited
path plus both byte-equality receipts to the existing R3 runtime runner. An
optional future `--source-file EDITED --case-id denied-growth` must verify the
entire frozen candidate bytes before use; those flags are a proposal, not an
existing command claim. Reuse original `denied-growth` from vector cases at
`61e26a79b6431c991cddf52cd4b94e9f5c8edc7c`, unchanged inputs and every expected
field. This exercises retained successful prefix, refused growth, drain and
release: four values sum10, first pop4, tag2, no live allocation. It is one
existing literal, separate from all32 original runtime cases and R3 additions.

Use both inline/shared emissions, actual checked provider and exact Core grants,
normal generated Core check/snapshot, actual C exports and typed Report4 ABI:
`bool vive_vector(uint64_t count, uint64_t seed, uint64_t capacity, uint64_t guard,
uint64_t *tag, uint64_t *total, uint64_t *first, uint64_t *drained)`.
If separately run, require 2 Reference and 6 native observations (O0/O2/fatal
ASan+UBSan per style), physical allocator histories and output sentinels. Reuse
the vector allocator observer/pure codecs and guarded recorder/retirement;
retire all six native binaries after subprocess consumers exit. Do not import
the historical direct runner's setup or adapt policy Report3/Result2 helpers.
No new expected values, adapters or broad runtime campaign is requested.

This gate establishes neither complete cost/task success nor a native theorem,
minimum2x, public facts/edit authority, general generics or new owning outcomes.
No Rust or other build outputs were created by this packet author.
