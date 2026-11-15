# Stored owning Result candidate

This proposed extension stores a private scalar-input factory call in one fresh local `pending`, then consumes it with one exhaustive destructive match. It adds no copying, assignment, owning-result parameter/public ABI, propagation, loop/scope or generic-sum grant. No compiler, model or target has run on this packet.

Seven histories are copied unchanged from the immediate-result packet at `5cd0b0c6c4b0cdeb94314612f473b6350f47692a`; two additive histories use Flow3 to trap after storage but before matching. The Ok case holds child7 and therefore requires conditional wrapper cleanup. The Err0 case is a Source refusal before acquisition and must not invoke a resource terminal. Both publish native false, preserve the two pointer sentinels, zero the value-root payload and expect Reference elements-held0. Heap-empty alone cannot prove that an erroneous terminal was never called on the Err route. No terminal/free counts are forecast.

Flow0..2 and all seven prior inputs/outputs/traps are reused exactly. Policy1 remains explicit Source refusal, not injected allocator failure; the actual acquire-error arm is handled but remains uninjected. `Err0` remains native true when returned normally, distinct from the new pre-match trap.

Five static recipes forecast linear-copy, second-selection, overwrite, unsettled-return and discarded-Ok refusals. Their codes and diagnostic priority are prospective. The discarded-Ok actor intentionally retains a later `bundle` use to require the custody rejection to occur first. A future typed-Core cleanup fault must be reviewed and admitted independently before it can count as a semantic counterexample; no admitted fault is asserted here.
