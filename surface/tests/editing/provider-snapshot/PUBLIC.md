# Proposed explicit provider-bound edit command

The internal editor now has source, transaction, independent physical-effect and
complete cost evidence. The next bounded admission exposes that same checker and
writer to agents through a CLI. It adds no Surface grammar or Core custody rule.
Keep this proposal distinct from implementation and public admission.

Proposed route:

```sh
./surface/vive edit inspect client.vive --entry choose \
  --core-library provider.vive --lake /path/to/pinned/lake
./surface/vive edit apply client.vive --entry choose \
  --core-library provider.vive --core-query compiled --lake /path/to/pinned/lake \
  --expect REVISION --body-file body.txt
```

An explicit provider selects the existing provider-bound profile. Its revision
covers the complete Surface graph and loaded Core provider closure, including
private bodies, unused imports and canonical target paths. Without a provider,
the scalar editor keeps its original profile and revision. The two token scopes
must not authorize one another. Interpreted/full checked queries remain default;
compiled queries are an explicit existing opt-in. Do not expose the modest
source-only recheck experiment as a new public mode.

The command replaces one selected root brace-delimited body. Inspection may
return a parseable semantic error for repair. Application checks the complete new
Surface graph against fresh checked provider metadata and reloads the provider
before single-file publication. Root symlinks/hard links, bodyless/imported-body
selection, injection, unsupported ownership, stale revisions and oversized UTF-8
sources refuse without replacement. Preserve source bytes outside the body,
permissions, lock/fsync behavior and applied-but-durability-unconfirmed replies.

Successful Surface validation still says `core_admission: not-run`. The CLI must
not run provider operations, compile native code, grant a foreign provider,
authenticate external completion or certify intent. Compiler, foreign-code,
test and intent changes remain unbound. Existing noncooperating-writer races
after final checks and non-atomic multi-file capture remain explicit.

## Frozen public-route expectations

1. Inspect/apply through actual subprocess CLI transport; replace only the chosen
   body and return the same next revision as fresh inspection. Preserve Unicode,
   permissions and unchanged siblings. Default and compiled replies agree.
2. Refuse old scalar/API revisions and changed private/unused/transitive provider
   sources, including equal-byte symlink retargets and restored mtime. No partial
   source or abandoned temporary may result from a rejected write.
3. Reject injected declarations, live-owner leaks, changed cleanup exit roles,
   bodyless/imported selection, missing edit arguments and library-only options
   without a provider. Preserve the existing scalar command behavior.
4. Distinguish a Core loaded-source refusal from failed refresh, I/O, invalid
   envelopes, timeout or old executable flags. No partial facts or stale fallback.
   Retain dependency diagnostics without inventing a Surface location. Define
   exact exit/status behavior before wiring the route.
5. Preserve the 64 KiB complete UTF-8 source budget. The lexer already enforces
   `S_LIMIT` before publication; the new boundary and multibyte controls retain
   it. Exactly-at-limit source remains inspectable. Do not replace the existing
   checker with a separate editor-only language.
6. Drive an actual accepted CLI edit through normal Surface export, Core
   admission, independent Reference observations and native O0/O2/fatal sanitizer
   receivers. Reuse the pure and real-file histories, including ordinary refusal,
   modeled traps, output sentinels and exact physical cleanup.

Core retains the shared spec/lock paths until its handoff. Public entry wiring
requires paired specification notes distinguishing ordinary source-only and
provider-bound revisions; native/ABI/resource profiles otherwise remain intact.
Selected context is a later separate slice, reusing `context.describe` on the
same checked snapshot with complete type/signature closure and explicit omitted
behavior. No flow-sensitive obligation summary or whole-agent saving is implied.

## Command status contract

Freeze these categories before wiring the new route. Successful inspection or
application writes one JSON value to stdout and exits 0. A semantic failure
returned *inside inspection* remains a successful inspection, with
`validation: surface-check-failed`; it is not successful source validation.

Source diagnostics, edit refusals and invalid parsed argument combinations
write `status: rejected` JSON to stderr and exit 2. A Core loaded-source refusal
retains the `S_CORE_REJECTED` diagnostic/dependency path and also exits 2.
Build, I/O, UTF-8, subprocess, malformed/unsupported envelope and old-tool failures
write `status: tool-error` to stderr and exit 3. A refusal or a failure before
replacement leaves the source intact. A failed response can follow a successful
replacement, so inspect the current source before retrying. Ordinary argparse
usage errors retain argparse's exit 2.

The new route uses this status contract for scalar and provider-bound edits.
The existing standalone `surface/tools/edit.py` command keeps its historical
behavior, including its original tool-error exit convention. Its scalar edit
implementation/revision is reused, not reimplemented. Body-file transport is
bounded before UTF-8 decoding; the complete resulting source retains the
language lexer's existing 64 KiB `S_LIMIT` rule.
