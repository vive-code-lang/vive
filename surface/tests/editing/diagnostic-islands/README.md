# Independent scalar return diagnostics

[The opt-in observer](../../../tools/diagnostic_islands.py) collects one real
Surface checker diagnostic per independent return body. It also reports the
ordinary whole-module checker result on the same captured input. It accepts
standalone modules containing declared numeric domains and explicitly typed
scalar functions with a single return. The default profile refuses calls.
Both profiles refuse imports, providers, effects, templates, and other
body forms. No production diagnostic path changes.

Every isolated check retains all declared domains and leaves the selected
function and its coordinates unchanged. Unselected functions are replaced
with same-width whitespace, keeping tabs and line endings. The tool reports
only actual S_NAME and S_TYPE diagnostics located in the selected return.
`expected` is the authored return contract. `blocked_ancestors` lists
operator sites from the return root toward the failing node; it does not
assign types to those nodes or imply that they have independent errors.
There is no partial evaluation, repair, edit authority, or Core admission.

With the current Surface driver built, from the repository root:

```sh
python3 -B -m surface.tools.diagnostic_islands MODULE.vive
python3 -B surface/tests/editing/diagnostic-islands/check.py
```

`--expect` refuses a mismatched input revision. A changed file identity,
bytes or canonical path during checking prevents publication of the report.
The regression includes independent repairs in either order and checks the
exact coordinates on a line shared with a function containing UTF-8, tabs,
and CRLF. The observer checks whole declarations, not new inference rules;
a later broadened profile needs an explicit dependency proof.

The November 27 check exited 0 with two independent diagnostics, four
repair/stability variants, opposing disk/overlay controls, five profile
fences, and the duplicate-name and stale-capture refusals. The CLI exits
were 0 and 2 for the positive and stale paths. This found two useful
fix locations before changing either declaration; it did not prove
that masking works for dependent declarations.

## One local scalar call

`--single-call` requires exactly one direct call between two distinct
functions in the same module. The call passes one caller parameter to an
explicitly typed one-parameter leaf. It refuses a shadowed callee name,
missing target, recursive call, second edge, and non-parameter actual.

If the leaf fails, the caller reports a `blocked` dependency with the
exact callee name and call site and its own `check_status` is `not-run`.
It does not repeat the leaf diagnostic or claim that any other part of
the caller's body passed. When the leaf passes, the observer checks an
overlay with both original declarations, not a substitute signature or
body. The caller reports `passed` or `failed` based on that check, with
its own error location when present. The other functions and ordinary
complete check keep their original reporting behavior.

```sh
python3 -B -m surface.tools.diagnostic_islands --single-call surface/tests/editing/diagnostic-islands/dependent.vive
python3 -B surface/tests/editing/diagnostic-islands/check.py
```

The matched November 28 runner exited 0. Both repair orders and an
unrelated edit preserved exact error ownership. A bare call showed
`not-run` even with no enclosing operator; a sibling name error and a
nominal caller error appeared only after the leaf passed. The
caller-plus-leaf check captured both complete original declarations,
kept a shadowing parameter valid, and refused a real same-length edit
between the leaf and caller checks. Three repaired Reference executions,
seven local-call fences, and the opt-in CLI passed.

## Reuse one parsed module

`--snapshot` parses the captured source once and uses those located
declarations for the whole-module check and every isolated check. It
retains all domains and selects the original target, plus the original
leaf for a caller. Every selected module goes through `Frontend.admit`;
no type result, failure, or syntax tree is cached for a later observation.
A blocked caller still gets no check. The report, profile gates and
final freshness guard are the same as for the default masking observer.

From the repository root, with the checkout's Surface driver and its Lean
modules built using the pinned toolchain:

```sh
python3 -B -m surface.tools.diagnostic_islands --snapshot --single-call surface/tests/editing/diagnostic-islands/dependent.vive
python3 -B surface/tests/editing/diagnostic-islands/compare.py --extra-functions 20 --rounds 3
```

The research process is [Snapshot.lean](Snapshot.lean), launched with
`lake env lean --run` from `core/`. Alternatively, `--adapter FILE` takes
a trusted executable that starts that adapter with the source-matched Lean
imports. The comparison also accepts `--surface-compiler FILE` for the
independent native driver's `serve` protocol. Neither flag selects a shell
command. There are no changes to the compiler's public protocol.

[The comparison](compare.py) adds independent returns to `dependent.vive`.
Each arm observes the same bytes, name, and revision. Before timing, it
checks coordinates, ordinary errors, blocked and healthy rows against
authored expectations. Every measured report must equal the independent
default observer's entire report. The experiment also exercises a
same-length changed revision, a real write during selection, parse and
profile refusals and the no-call profile.

The JSON receipt contains raw paired samples, separately for blocked,
changed, failed-caller and healthy inputs. One process serves both arms;
each input has an unrecorded warm-up pair, then the first arm alternates.
`parses`, `parsedBytes` and `parseNs` count and time parser invocations
(UTF-8 bytes, monotonic nanoseconds). The overlay control models the two
initial syntax parses, then reparses the full source or actual whitespace
overlay for each check. It does not time the production driver's graph
filesystem walk, wire outline serialization or physical-source dispatch.
`checks` counts real frontend admissions; `checkedDecls` counts declarations
submitted, including domains and the whole module, not declarations proven
before a failure. `checkNs` times admission, excluding subset selection.
`wallNs` spans the whole Python observation, including capture, hash, IPC,
profiling, checks and freshness validation, but not process startup, oracle
checks, fixture writes or Core execution. Compare paired samples within
one case and build; these are not editor latency or application benchmarks.

## Time a failed edit and its repair with native binaries

[The startup-inclusive study](compiled_edit.py) copies the unmodified
[named-export example](../../named-exports/left.vive), breaks the private
helper by changing `n + 1` to `x + 1`, then restores the original bytes.
The public `left` must be blocked only while `step` fails. The study checks
the exact return, operator, error and call sites, compares complete reports
and refuses each preceding revision even though the edit has the same
length. After repair, `left(3)` returns 4 and `left(7)` traps.

Use x86-64 Linux, Python 3.11+ and the pinned Lean toolchain. Both executables
must be native builds of the **same checkout**, not shell launchers or
`lean --run`. On a host with room for a normal Core build, the following
adds the study target to a temporary copy of the existing Lake configuration.
Run from the repository root:

```sh
(
  cd core || exit 1
  config=$(mktemp --suffix=.toml)
  trap 'rm -f "$config"' EXIT
  cat lakefile.toml > "$config"
  printf '\\n[[lean_exe]]\\nname = "diagnosticSnapshot"\\nsrcDir = "../surface/tests/editing/diagnostic-islands"\\nroot = "Snapshot"\\n' >> "$config"
  lake -f "$config" build surfaceCompiler diagnosticSnapshot
) &&
python3 -B surface/tests/editing/diagnostic-islands/compiled_edit.py \
  --surface-compiler core/.lake/build/bin/surfaceCompiler \
  --adapter core/.lake/build/bin/diagnosticSnapshot
```

Each of 12 pairs contains a failure and repair. For each state, the
ordinary CLI uses the real Surface `serve` path and the snapshot CLI uses
the compiled research adapter. The first arm alternates. Wall time starts
before spawning Python and ends after CLI output and process exit; it
includes compiler startup, revision hashing, parsing, checking and report
serialization. Input writes, expected revision preparation, validation and
the final executions are outside the clock. Processes are fresh, not the
OS page cache. The receipt includes the executable digests, reports, raw
observations and paired snapshot/ordinary ratios.

Decision rule: require the upper end of the paired ratio band to be below
0.90 for **both** edit states before investigating a default change. The
band uses the third and tenth ordered ratios out of twelve; it describes
one host and module, not a guarantee for editor workloads. The two arms
use different native entry points; their end-to-end difference cannot be
attributed solely to parsing.

The [compiled run and raw samples](../../../../benchmarks/results/2026-12-11-surface-compiled-edit/README.md)
show complete report agreement, but neither edit state met that threshold.
