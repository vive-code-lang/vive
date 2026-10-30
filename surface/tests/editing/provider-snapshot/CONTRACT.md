# Provider-bound editing experiment

Freeze these obligations before extending the scalar body editor. This is a
Surface tooling experiment; it does not change either language, the ordinary
editor, Core's public projection or any execution permission.

The first deliverable is a checked provider snapshot. Use Core's existing
`readInput` and `Declarations.ofSource` on the **same loaded texts**. Do not infer
the dependency closure from Python imports, public declarations or emitted C.
Retain canonical paths and exact UTF-8 contents, including private bodies and
unused loaded imports. A Git blob identity of a domain-separated manifest binds
this source closure; it is not a semantic fingerprint or a proof.

The frozen provider below imports `number.vive` and `unused.vive`. Changing the
number from 7 to 8 changes the acquired owner's value without changing any
declaration. Changing unused's 11 to 12 also invalidates the source snapshot.
Renaming/reordering formals, rejected Core, missing dependencies, a changed
import target and a retargeted symlink cannot reuse the old revision. An exact
restoration may reuse the original revision: no monotonic edit history is claimed.

Required snapshot controls:

| ID | Operation | Independent expectation |
| --- | --- | --- |
| PS01 | Query unchanged fixture twice | Equal interface, exact three-file closure and revision |
| PS02 | Change private provider body only | Same public interface; different source revision |
| PS03 | Change number 7 to 8 | Same interface; different revision; Core execution returns 8 |
| PS04 | Change unused 11 to 12 | Same interface; different revision |
| PS05 | Restore exact original bytes | Original revision restored |
| PS06 | Retarget an imported symlink to equal bytes | Different canonical dependency identity |
| PS07 | Change source during/after capture | No successful current snapshot |
| PS08 | Invalid Core or missing dependency | Explicit refusal/tool failure; no successful partial snapshot |
| PS09 | Refresh failure | No stale declaration fallback |
| PS10 | Malformed, duplicate or mismatched snapshot paths/texts | Refuse before use |

The subsequent writer must bind both the complete Surface graph and this
provider snapshot, check the replacement's entire Surface graph using that
captured interface, and recheck both closures before publication. Preserve the
existing root-only, single-body, injection, custody, stale-retry, race, crash and
durability tests. Resource declarations have no editable body. Invalid ordinary
custody, leaking a live owner and changed exit roles must refuse without a write.

Only the selected Surface entry file is atomically replaced. Compiler versions,
foreign implementations, tests, intent and the world are not bound. Filesystem
reads are not a multi-file transaction; a noncooperating writer can still race
after the last check or change and restore bytes between checks. Fresh validation
never means unchanged behavior or completed Core/native execution. Keep these
limits in replies and documentation, and measure all query and context costs.

Before considering public resource-edit admission, exercise an accepted edit
through actual Core Reference and native output with independent expectations,
then retain refusal cases and review both spec boundaries. This contract alone
does not enable the normal editor or establish the whole-agent token target.

[`edit-cases.json`](edit-cases.json) fixes the subsequent finite execution
expectations before its receiver. The initial client returns each valid seed.
Replacing `choose` returns 3. Replacing `run` then returns ordinary `Err(4)` for
seed 4, traps during a zero-domain conversion for seed 5, and returns 3 otherwise.
Both failure paths have an acquired owner; explicit success consumes it. Ingress
10 and the maximum word trap before acquisition. Null expected outputs denote
the modeled trap; native output pointers must retain sentinels 111 and 222.
These are declared development controls, not unseen oracles or physical resource
release measurements. Both emission strategies and three native profiles are
required; no skipped stage counts as success.
