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

Next qualify real FileStore publication/reopen and injected post-replace fsync
uncertainty at a committed source, then the complete inspection-to-capsule route.
Public command/schema/basis, portable installation and failure-inclusive agent
cost gates remain open. Both language specs keep their current public meanings;
the private codec changes no Source grammar, Core ABI or writer `--expect`.
