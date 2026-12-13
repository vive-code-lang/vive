# Two nested synchronous owners

The [program](program.vive) reads the outer file while an inner lease is
live. It settles the inner owner first. [Joined exits](joins.vive) check
another value after both acquisition branches have settled their owners.
The [transition](transitions/README.md) can replace the inner lease or
return it to the caller. In each case the failure handler refers to the
owner that is still live.

From the repository root, run the component tests and the two replays.

```sh
./vive check surface/tests/resources/nested/program.vive
python3 -m unittest surface.tests.component.test_nested_owners
python3 surface/tests/resources/nested/replay.py
python3 surface/tests/resources/nested/replay.py --migrated
```

The last command [migrates](../../../../docs/migration.md) the original
draft programs and providers. Each replay checks 42 nested, 6 joined and
14 transition histories. The scripted Reference provider checks results.
The native observer records file operations and releases at O0, O2 and
with address and undefined-behavior sanitizers. Forcing a retained
refusal to succeed changes both the result and the native read history.

The [private worker clients](../../modules/resources/README.md) use the same
lease policy. The [variant example](choice.vive) returns one or two fresh
owners while a caller retains an older one.

## Historical qualification

This is the retained two-file qualification. The later
[four-acquisition packet](../stack-four/README.md) extends ordinary S-OWNER-006
admission while preserving this 42-history corpus and two-handle model/observer.
The old third-owner refusal is explicitly adopted in the new Source checks;
reproduce this historical receiver at its producing revision. The new receiver
owns the current widened-profile qualification.

The development checker admits two live owners with strict LIFO consumption.
Both call strategies pass actual Core/reference/native qualification. The previous
single-owner sources and oracles remain controls. The new source uses two opaque,
unanchored owners of the same nominal type; ownership identity must remain
separate. Ordinary finalization is explicit and consumes the most recently
acquired live owner first. Attempts to consume an outer owner while the inner
owner is live must reject. General independent close order is separate work.

The operation uses the outer handle while both are live. Normal finalization
runs inner then outer, while the returned report retains error causes in
operation/outer/inner order. Every ordinary success/refusal combination, including
zero-valued errors, must survive. A refused second acquisition still requires
settling the first owner; both acquisition and cleanup errors must be retained.

Modeled Surface traps publish no result. Generated cleanup must finalize the
remaining owners once each, in reverse acquisition order. Explicit inner cleanup
consumes that owner on both ordinary exits before its payload is guarded. A later
trap must therefore finalize only the outer owner. Failed generated cleanup must
still attempt the remaining finalizer, without interpreting an ordinary cleanup
payload as another Surface guard. Core/native/provider faults and cancellation
remain outside this modeled-trap guarantee.

The native observer uses two independent temporary files and record ordered
open/read/close events, finalization counts and remaining live files. The separate
Core model is generated from provider inputs only and does not implement physical
file effects. Neither observer may import compiler code or derive expected values
from emitted output. Foreign-module authority remains explicit.

The frozen matrix has 42 literal observations and twelve refusal sources.
Include helper traps with another owner live, zero-iteration loop restoration,
invalid finalizer payloads, refused acquisition, same-nominal identity, forbidden
outer-first consumption and a third live owner. Both C compiler cohorts pass the frozen matrix.

The observer injects ordinary close refusal only after the physical `fclose`
succeeds. An actual file-operation failure aborts the test; it is not converted
into an expected language outcome. The Core model observes result values and
checked custody, while physical close order/counts come from the native observer.
Neither path establishes safety for arbitrary foreign providers.

Before changing admission, the checked library and all 42 generated provider
models admitted; the full Surface client rejected at the previous one-owner
guard. The twelve refusal sources parsed and rejected. Those preimplementation
checks were fixture validation, not a passing two-owner integration result.

The checker tracks acquisition order through branches and loop edges, allows
editing either live owner, and permits consumption only of the innermost one.
A third live owner, acquisitions/transitions inside loops, or an acquiring helper
called with a live caller owner remain refused. Retained private helpers still
accept at most one owner. No syntax, generated runtime registry or ordinary
cleanup policy is added. Final linked Core admission remains mandatory.

The later six-case `joins.vive` holdout, frozen at `e085eac`, closes all live
owners on every continuing branch before a checked conversion. The original
nested emitter restored an already-consumed outer owner after rendering an
acquisition cleanup block; final Core admission rejected the stale join. The
continuation now follows a continuing arm, whose ordered custody is checked
against the others. Terminal arms cannot determine the continuation. The same
rule applies to owner transitions. These later cases remain separate from the
original 42-case corpus. Use `replay.py --joins` for their actual-flow checks.

## Qualified replay

```sh
python3 surface/tests/resources/nested/replay.py --lake /path/to/lake \
  --cc clang --artifacts /tmp/vive-nested-clang --report /tmp/vive-nested-clang.json \
  --core-tools-built-from COMMIT --require-clean-source
```

Use fresh artifact/report paths for GCC and for `--joins`. The built-from argument
records the caller's actual Core tool provenance; it does not build or attest the
tools. At Surface `ee779ce`, rebuilt Core tools from `6853363` pass 84 reference
and 252 native observations per compiler, plus 12 reference /36 native join
holdouts. Each run checks twelve source refusals, four missing/wrong declaring
module grants and an admitted wrong-owner mutation. Clang/GCC cover O0, O2 and
ASan/UBSan. All four trap output words retain their sentinels.

The mutation reads the inner file through the other live same-nominal handle.
Core admits it and both observers detect the wrong value; the native observer
also identifies the wrong read event despite unchanged close counts. Earlier
runs on D26 tools matched the original matrix but failed the mutation model's
relative import path. They remain failed records, not passing cohorts.

The current-source older helper, loop and transaction-ticket corpora also pass
with Clang (26/78, 40/120 and 40/120 reference/native observations respectively).
These retain their original sources and expectations. See the [complete evidence](../../../../docs/spec/results/surface-nested-owners.json),
which preserves actual source/tool bases and initial incomplete attempts.

The [later nested-transition holdouts](transitions/README.md) additionally qualify
selected new/retained owners with an outer obligation still live, both arm orders
and post-transition cleanup joins. They preserve separate source/tool provenance.
