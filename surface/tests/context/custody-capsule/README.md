# Independent capsule byte fixtures

These expected values were authored and sealed before the private codec source.
They are synthetic historical records, not transcripts of a producer execution.
The [contract](CONTRACT.md), [nine behavior groups](CASES.json),
[literal case plan](LITERAL-CASES.md) and [refusal recipes](REFUSALS.json) define
the independent gate. The private codec now passes its first independent
nine-method component run in normal and optimized Python. Real disk and producer
qualification remain separate.

| Literal | Coverage | W bytes | R bytes | F bytes |
| --- | --- | ---: | ---: | ---: |
| M01 | Owner, requested alias, Unicode/CRLF, full interface metadata | 8,856 | 12,328 | 865 |
| M02 | Separate shadowed binding identities | 9,199 | 12,078 | 899 |
| M03 | Synthetic active-empty loop and arbitrary return-contract data | 8,467 | 11,225 | 876 |

[literals.json](literals.json) binds the nine exact files. R contains the complete
objects, observation, scope and presenter inputs. W supplies the exact companion;
F supplies the independently assembled compact arrays and scoped reference.
A test loader can reconstruct each input from those files without duplicating
their expanded JSON trees or calling the codec to invent expected output.
Preserve the byte fixtures; never rewrite them from implementation results.

Root's existing pure formatter and fact/header checks agree with all three sealed
baselines. That checks compatibility of the independent data, not the new codec,
Source admission, current freshness or execution history. The full-focus ceiling
is tested as a framing boundary unless a valid complete observation can reach it.
These sizes establish no whole-task token, latency or deployment improvement.

## Component result and remaining gate

The reviewed private v2 source is byte-identical to the maintained codec. Root's
three prepare-only goldens pass per mode. The independently authored harness then
passes nine methods per mode, with 61 labeled records including 53 refusals and
zero guarded compiler, process, network or filesystem effects. No test is skipped
and no first execution failure occurs. Source-error priority is delegated to the
existing join controls; nominal focus and raw-store limits retain their explicit
framing/capacity labels. Simulated sync/reopen is not real disk qualification.

Static review corrected the original unrun draft before execution: a later
readback could mask earlier reported fsync uncertainty. V2 checks that uncertainty
first and preserves the original cause, then requires exact committed retrieval
for confirmed publication. The independent byte fixtures and assertions did not
change to accept the repair.

Maintained placement preserves the complete independent test block unchanged.
Its initial guarded standalone run also passes all nine methods and the same 61
records per mode. Three additional post-review methods exercise exception-object
sync causes, failing required sync getters and failing error-detail getters. All
twelve methods now pass per mode, with 64 labeled records including 56 refusals;
ordinary discovery and eleven adjacent modules pass 130 methods per mode. These
three controls were selected after static review, separate from the original
pre-code nine. Both generated specification editions remain current. The guarded
standalone process and ordinary discovery have separate instrumentation scopes.

```sh
.venv/bin/python -I -S -B surface/tests/component/test_custody_capsule.py
.venv/bin/python -I -S -B -O surface/tests/component/test_custody_capsule.py
.venv/bin/python -B -m unittest surface.tests.component.test_custody_capsule
```

## Real disk publication and reopen

At `4efadf715`, the [disk receiver](disk.py) ran on Linux x86-64 overlayfs
with Python 3.12.3. Normal and optimized Python each exited 0. For all three
sealed fixtures, publication returned the exact expected focus. After closing
the writer, a fresh FileStore opened the snapshot and retrieved the original
wire and capsule byte for byte.

A fourth case injected `EIO` into the directory fsync after observing that the
snapshot inode had been replaced. Publication raised `durability-unconfirmed`
and preserved errno 5. A fresh handle could read both exact companions. A
reopen establishes visibility on this host; power-loss survival remains untested.

```sh
python3 -I -S -B surface/tests/context/custody-capsule/disk.py
python3 -I -S -B -O surface/tests/context/custody-capsule/disk.py
python3 scripts/artifacts.py restore inspection-capsule-disk-linux --from release
python3 -O .research-cache/evidence/pattern-in-scope/inspection-capsule-disk-linux-20261113/saved.py
```

The [saved disk runs](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/inspection-capsule-disk-linux-20261113.tar.gz)
use the independently authored historical values.

## From a live inspection to a stored capsule

The healthy [J01 case](../custody-owned-join/README.md) ran through the normal
private inspection API, sealed declaration query and captured worker at
`99083ead4` on Linux. In normal and optimized CPython 3.12.3, the worker and
parent both exited 0. In each run the compact reply decoded to the frozen
J01 facts, and a fresh FileStore returned the exact worker output and capsule.

| Python | Worker output | Stored capsule | Compact reply |
|---|---:|---:|---:|
| Normal | 9,013 bytes | 12,647 bytes | 860 bytes |
| Optimized | 9,045 bytes | 12,667 bytes | 860 bytes |

The two runs used separate directories. Their recorded dependency paths and
interpreter flags differ. The byte counts describe these individual runs.
Public installation, CLI, edit authority and whole-agent cost remain open in
[#307](https://github.com/vive-code-lang/vive/issues/307).

The [live evidence](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/live-inspection-capsule-linux-20261113.tar.gz)
includes the driver, input-selection and replay instructions, raw replies and
both disk snapshots. The initial offline reader failed to find its sibling
presenter in safe-path Python. The corrected reader passed after restoration.

```sh
python3 scripts/artifacts.py restore live-inspection-capsule-linux --from release
python3 -I -S -B -O .research-cache/evidence/pattern-in-scope/live-inspection-capsule-linux-20261113/saved.py
```
