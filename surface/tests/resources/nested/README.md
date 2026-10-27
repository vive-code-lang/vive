# Two nested synchronous owners

The development checker admits two live owners with strict LIFO consumption.
Runtime qualification is pending; the previous single-owner sources and oracles
remain controls. The new source uses two opaque,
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
outer-first consumption and a third live owner. Runtime qualification is pending.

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
