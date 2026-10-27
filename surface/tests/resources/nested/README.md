# Two nested synchronous owners

This is a proposed bounded extension, not implemented support. The previous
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

The native observer will use two independent temporary files and record ordered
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
models must admit; the full Surface client must still reject at the current
one-owner guard. The twelve refusal sources already parse and reject. These are
fixture checks, not a passing two-owner integration result.
