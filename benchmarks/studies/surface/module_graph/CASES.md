# Module edits on a five-file import graph

Use the existing `surface/tests/modules/fixtures` clients on the default Surface profile. Entry imports `units` twice, two modules which both import `units`, and the independent `other` module. Run the public `surface/vive api` command with no entry filter. The selected compiler is `84594fca53d42c9d7b5dc6c286650287cf6b4b16`. The study adds observations only.

The baseline selects the complete interfaces of all five roots. For each edit take a fresh, separate copy of the baseline inputs. An edit revision includes every source byte reachable from a root. Compare it with the same project's clean revision and observe the production graph's `unchanged()` predicate. A body or domain change in an unrelated root cannot invalidate a graph that does not import it. A changed private body may leave an unchanged public API.

| Case | Modification relative to the original fixture | Changed source revisions and stale retained graphs | Changed APIs | CLI status |
| --- | --- | --- | --- | --- |
| original | No edit | None | None | 0 for all roots |
| private-units | In `units.step`, replace `n + 1` with `n + 2` | entry, left, right, units | None | 0 |
| public-units | In `units`, widen public `N` from 0..7 to 0..8 | entry, left, right, units | entry, left, right, units | 0 |
| other-private | In `other.step`, replace `n + 2` with `n + 1` | entry, other | None | 0 |
| broken-provider | Replace `module units;` with `module typo;` | entry, left, right, units | Imported clients cannot publish an API. Direct units changes its public module identity. Other stays unchanged. | 2 and S_IMPORT for entry, left and right; 0 for units and other |
| restored | Change `units.step` privately, then restore its exact bytes | None | None | 0 |

A missing imported identity produces empty stdout, one diagnostic on stderr, and the importing `units` token as the source position. Separate workers must return the same status and complete output streams. A public domain change must move the selected `units.N` upper bound to 8 while the independent `other.N` remains 7. A root-private edit must preserve the complete prior API, including its fingerprint. All three stale-client revision observations on the broken provider use its exact retained source listing; the normal loader fails before returning a graph, so an edit token is unavailable on those rejected roots.

Measure fresh public CLI processes and repeated public CLI calls in a persistent process separately. Measure wall time, user/system CPU, and process peak resident set size with native OS accounting; distinguish high-water RSS from allocation per invocation. Independently run retained graph freshness and a clean graph read/check. Compare the original two cold interpreters and the warm process byte for byte on every selected root and edit. Warm measures interpreter/module reuse; each command still loads a fresh Surface graph. Disk page-cache state is uncontrolled. Historical focused-store and installed-compiler caches are separate features; the normal pure-module loader has no persisted interface cache to corrupt.

The reader must preserve per-case statuses, complete kernel/raw worker receipts and the first failed attempt if any. A failed experiment can establish a correction but cannot be relabeled. Report timings as compiler measurements, separate from native compilation, linking and generated-program runtime.

The first Linux run retained 270 matching public API calls. Its direct Python wait4 readings inherited a 25.5 MiB parent high-water floor. The additional memory trial uses the project's existing small native RSS launcher to measure the same command, compares both complete streams and status, and records an empty-command baseline. Direct cold timing stays separate from the native RSS wrapper.
