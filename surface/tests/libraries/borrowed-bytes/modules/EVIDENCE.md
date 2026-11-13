# Retained byte-module evidence

The [private evidence release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
contains `byte-modules-tools-20261112-v2.tar.gz`: 198 regular members,
993,565 logical bytes (125,371 compressed). It retains the runtime campaign and
separate tool histories, their frozen inputs, producing patches, first failed
forecasts and the unchanged-unit regression that narrowed admission.

```sh
python3 scripts/artifacts.py restore byte-modules-tools --from release
root=.research-cache/evidence/pattern-in-scope/byte-modules-tools-20261112
python3 -O "$root/review_saved.py" "$root"
python3 -O "$root/review_tools_saved.py" "$root"
```

The runtime producer at `28f88f699` (standalone baseline) and `5c20e26e7` plus
its retained narrowed patch (imported client) recorded 72 Reference and 144
native observations across 32 compiled clients. Lawful/window rows account for
64/128; separately scripted provider refusals account for 8/16. Both requested
window modes emit identical Core. These are explicit CRC-history reuse, not new
independent algorithms. The exact captured Core tool identities match between
phases; this does not qualify subsequent Core optimizer commits.

The independent tool producer at `76f8cdea9`, with inputs frozen at `ef735fb8d`,
recorded eight histories and 13 actual CLI commands: API/context closure,
dependency freshness, stale/private edit refusals, successful physical editing
and refreshed context. It has zero program runtime observations/builds. Its first
provider query automatically rebuilt the declaration host with Lean/C; the
archive discloses that host compilation separately.

All member bytes, modes and digests were checked after fresh download and normal
restore. Both optimized-Python saved readers pass. These readers inspect saved
evidence; they do not execute current tools. The original scratch evidence was
preserved. All 32 native binaries had already been removed after their consumers,
retiring 536,560 logical bytes. No new native theorem, current-optimizer result,
performance result or whole-agent token gain follows from archive verification.
Original license and notice files are included.
